PYTHON ?= python3
MDTEXPDF ?= mdtexpdf
PAPER_PDF := robin-budget-sobolev-green-diagonal-minimax.pdf

.PHONY: all check c99 figures pdf lean sums verify-sums clean

all: check c99 figures pdf

check: results/verify.txt results/crosscheck.txt

results/verify.txt: code/verify.py
	@mkdir -p results
	$(PYTHON) -B code/verify.py > $@
	@tail -n 1 $@

results/crosscheck.txt: code/crosscheck.py
	@mkdir -p results
	$(PYTHON) -B code/crosscheck.py > $@
	@tail -n 1 $@

c99: code/certify_robin_sobolev.c code/test_c99.sh
	bash code/test_c99.sh

figures:
	$(PYTHON) -B code/make_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.png)
	$(MDTEXPDF) convert --read-metadata $< $@

intro/intro.pdf: intro/intro.md $(wildcard figures/*.png)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf

lean:
	cd lean && lake exe cache get && lake build

sums:
	find README.md paper.md $(PAPER_PDF) intro code figures lean/RobinSobolev lean/RobinSobolev.lean lean/Challenge.lean lean/AxiomsCheck.lean lean/lakefile.lean lean/lean-toolchain lean/lake-manifest.json results -maxdepth 2 -type f ! -name SHA256SUMS ! -name '*.pyc' ! -path 'results/pdf_pages/*' | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf
