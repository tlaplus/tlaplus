---- MODULE UnicodeStringFingerprintViolation ----
\* Regression test for https://github.com/tlaplus/tlaplus/issues/1538
\* U+00E9 ("é") and U+01E9 ("ǩ") share the same low byte.
VARIABLE s

Init == s = "a"
Next == s' \in {"é", "ǩ"}
Inv == s # "ǩ"
====
