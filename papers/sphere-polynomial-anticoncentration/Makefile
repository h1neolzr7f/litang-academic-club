.PHONY: verify prior-art paper audit all

verify:
	python3 scripts/01_verify_independent.py lean/mo-467022.lean reports/verification_report.json

prior-art:
	python3 scripts/02_audit_prior_art.py mo-467022 reports/prior_art_report.json

paper:
	python3 scripts/04_build_paper.py paper/main.tex

audit:
	python3 scripts/03_review_harness.py .

all: verify paper audit
