PDF = main.pdf

all: $(PDF)

$(PDF): main.tex references.bib figures/fig1_bound_gaps.pdf figures/fig2_excess_cycle.pdf
	pdflatex -interaction=nonstopmode -halt-on-error main.tex
	bibtex main
	pdflatex -interaction=nonstopmode -halt-on-error main.tex
	pdflatex -interaction=nonstopmode -halt-on-error main.tex
	pdflatex -interaction=nonstopmode -halt-on-error main.tex

clean-aux:
	rm -f main.aux main.bbl main.blg main.log main.out main.toc

clean: clean-aux

.PHONY: all clean clean-aux
