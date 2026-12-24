(lang dune 3.25)
(using rocq 0.14)
(name rocq-ticl)

(license "MIT")
(authors "Eleftherios Ioannidis" "Yannick Zakowski" "Paul He")
(maintainers "Eleftherios Ioannidis")
(source (github vellvm/ticl))
(bug_reports "https://github.com/vellvm/ticl/issues")

(generate_opam_files true)

(package
 (name rocq-ticl)
 (synopsis "Library for structural temporal logic proofs over coinductive trees.")
 (version 2.0.0)
 (depends
  (rocq-core (>= 9.3))
  (rocq-stdlib (>= 9.2))
  (coq-ext-lib (>= 0.11.3))
  (rocq-coinduction (>= 1.22))
  (rocq-equations (>= 1.3.1))
  (rocq-relation-algebra (>= 1.9.0))
  rocq-itree
  rocq-ctree
 )
)
