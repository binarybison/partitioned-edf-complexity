# make setup      create a local opam switch in ./_opam with Rocq, MathComp and Prosa
# make            compile the development (make -jN for N parallel jobs)
# make check      compile from scratch and check the output of Print Assumptions
# make rocqchk    recheck the main theorems and all they use with the standalone checker
# make validate   compare the graph with an independent Python implementation
# make install    install the compiled files into the current switch
# make clean      remove the compiled files

OCAML := ocaml-base-compiler.4.14.2
PROSA := git+https://github.com/PROSA-Project/prosa.git\#v0.7

# Number of parallel jobs for check and validate.
JOBS ?= 4

all: Makefile.rocq
	$(MAKE) -f Makefile.rocq

Makefile.rocq: _CoqProject
	rocq makefile -f _CoqProject -o Makefile.rocq

setup:
	opam switch create . $(OCAML) --no-install \
	  --repositories=default,rocq-released=https://rocq-prover.org/opam/released
	opam pin add --switch=. --yes rocq-prosa "$(PROSA)"
	@echo 'Now run: eval $$(opam env)'

# Every Print Assumptions must report "Closed under the global context".
check: clean
	$(MAKE) -f Makefile.rocq -j$(JOBS) > build.log 2>&1 || (tail -n 40 build.log; exit 1)
	@stated=$$(cat theories/*/*.v | grep -c '^Print Assumptions'); \
	closed=$$(grep -c '^Closed under the global context' build.log); \
	echo "$$closed of $$stated audited statements are closed under the global context"; \
	test "$$stated" -eq "$$closed" && ! grep -q '^Axioms:' build.log

rocqchk: all
	rocqchk -silent -o -Q theories PartitionedEDF PartitionedEDF.strong_pscp.main_theorems

validate: all
	python3 validation/validate.py --jobs $(JOBS)

install: all
	$(MAKE) -f Makefile.rocq install

clean: Makefile.rocq
	$(MAKE) -f Makefile.rocq cleanall

.PHONY: all setup check rocqchk validate install clean
