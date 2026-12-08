.PHONY: build verify-python paper comparator

build:
	lake exe cache get
	lake build MarkovCotype Solution

comparator:
	lake env comparator comparator.json

verify-python:
	python3 scripts/probe_l1_markov_cotype.py

paper:
	tectonic paper/main.tex
