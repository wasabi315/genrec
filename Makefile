FLAGS =
LIBRARIES =

.PHONY: lib app clean clean-lib clean-agdai clean-hs

lib: src/GenRec/Example.agda
	mkdir -p lib
	agda2hs $(FLAGS) $(LIBRARIES) $< -o lib

clean: clean-lib clean-agdai

clean-lib:
	rm -rf lib

clean-agdai:
	find src -iname '*.agdai' -delete
	rm -rf _build docs/_build

app: lib
	cabal build

clean-hs:
	rm -rf dist-newstyle
