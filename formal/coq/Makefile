# Coq 8.20.1, its standard library and GNU Make.
COQC ?= coqc
COQDEP ?= coqdep
COQCHK ?= coqchk
VFILES := $(sort $(wildcard *.v))
VOS := $(VFILES:.v=.vo)
FLAGS := -Q . Snitch
MODULES := $(addprefix Snitch.,$(VFILES:.v=))

.PHONY: all verify clean check-project
.DELETE_ON_ERROR:
all: $(VOS)

%.vo: %.v
	$(COQC) -q $(FLAGS) $<

Inspect.vo: Inspect.v
	$(COQC) -q $(FLAGS) $< > assumptions.txt

.deps: $(VFILES) Makefile
	$(COQDEP) $(FLAGS) $(VFILES) > $@

ifneq ($(MAKECMDGOALS),clean)
-include .deps
endif

check-project:
	@{ echo '$(FLAGS)'; printf '%s\n' $(VFILES); } | diff -u _CoqProject -

verify: check-project all
	@$(COQCHK) -silent -o $(FLAGS) $(MODULES) > coqchk.txt 2>&1 || { cat coqchk.txt; exit 1; }
	@cat coqchk.txt
	@awk '/^\* Axioms:/ { a = 1; next } /^\*/ { a = 0 } a && NF { print $$1 }' coqchk.txt | LC_ALL=C sort | diff -u foundations.txt -
	@test "$$(grep -c ': <none>' coqchk.txt)" -eq 3 || { echo "Unexpected kernel safety summary"; exit 1; }
	@echo "Recursive verification succeeded."

clean:
	rm -f -- *.vo *.vos *.vok *.glob .*.aux .deps .lia.cache .nia.cache .nra.cache .lra.cache assumptions.txt coqchk.txt
