.PHONY: verify paper audit all

verify:
	python3 scripts/01_verify_artifact.py lean/oeis-a035319.lean reports/verification_report.json

paper:
	python3 scripts/04_build_paper.py paper/main.tex

audit:
	python3 scripts/03_review_harness.py .

all: verify paper audit
