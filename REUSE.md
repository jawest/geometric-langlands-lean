# Reuse decisions

- **Direct dependency:** Mathlib's
  [Adjunction API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/Adjunction/Basic.html#CategoryTheory.Adjunction.rightAdjointOfEquiv)
  supplies the functor and adjunction from objectwise Hom equivalences natural
  in the spectral variable. The GLC-specific normalization stays here.
- **Reference only:** The [public GRH rewrite](https://github.com/lsernau/grh-lean)
  is useful for future arithmetic examples. Its arithmetic representation
  and cohomology structures do not give the categorical spectral stack or
  Ran-space Hecke action. No GRH code imported or copied.
- **Reference only:** [Manjul Bhargava's cyclic-reduction project](https://hexagonmath.org/2610.00699v1)
  formalizes deductions from analytic and arithmetic inputs not used here.
- **Scheme-level lead:** The anonymous
  [resolution sources posted by Bhargav Bhatt and János Kollár](https://www.math.ias.edu/~bhatt/resolutions/index.html)
  have a [flat-surjective ideal-sheaf pullback lemma](https://github.com/CBirkbeck/resolutionOfSingularities/blob/31c5631b817735908d72adef5215744094d0782a/ResolutionCharZero/Descent/FlatDescentIdealSheaf.lean).
  That is not categorical descent of D-modules. No code copied or vendored;
  redistribution terms were not verified.
