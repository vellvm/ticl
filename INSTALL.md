Installation instructions
========================

This document provides instructions for installing and checking the proofs
for 'Ticl' the Structural temporal logic for mechanized program verification
on a Linux or MacOS system. If you are running on Windows, most of these
instructions should still apply, but you may need to adapt to the package
manager of your choice.

# Prerequisites

## OCaml

Using your package manager, install `opam-2.3.0` or later. For example, on Ubuntu:

```bash
sudo apt install opam
```

Then, initialize `opam`:

```bash
opam init
```

We recommend a dedicated switch for Ticl:

```bash
opam switch create ticl-rocq9.3 ocaml-base-compiler.5.3.0 --no-switch -y
```

## Rocq

Ticl depends on the Rocq proof assistant for proof verification, version 9.3.
Add the Rocq package repository to the switch:

```bash
opam repository add rocq-released https://rocq-prover.org/opam/released --switch ticl-rocq9.3 -y
```

## Ticl dependencies

Ticl's model is the choice tree (`ctree`) of the `rocq-ctree` library
(`vellvm/ctrees`, branch `rocq9.3`), which depends on `rocq-itree`
(`DeepSpec/InteractionTrees`, branch `new-coinduction-opam`). Both are pinned
in `rocq-ticl.opam`, so a single command installs every dependency (Rocq,
dune 3.25, ctrees, itrees, coinduction, equations, relation-algebra, ext-lib)
from the root of the repository:

```bash
opam install --switch ticl-rocq9.3 -y dune.3.25.0
opam install --switch ticl-rocq9.3 --deps-only -y .
```

If opam cannot resolve the two pinned packages, pin them explicitly and retry:

```bash
opam pin add --switch ticl-rocq9.3 -n -y rocq-ctree.2.0-dev git+https://github.com/vellvm/ctrees.git#rocq9.3
opam pin add --switch ticl-rocq9.3 -n -y rocq-itree.dev git+https://github.com/DeepSpec/InteractionTrees.git#new-coinduction-opam
```

## Building and checking Ticl proofs and documentation

To typecheck all proofs in TICL, from the root of the artifact folder, run:

```bash
cd ticl
opam exec --switch ticl-rocq9.3 -- make
opam exec --switch ticl-rocq9.3 -- make doc
```

The last command also generates the documentation for Ticl in HTML format.
For artifact evaluation, the list of all lemmas can be found in `_build/default/main.html`.
Open that file in your browser to see an index of all the lemmas in the paper and how they
correspond to the Rocq development.
