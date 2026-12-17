# A rank-one comparison on the dual-number projective line

The scheme in this calculation is the explicit gluing of two spectra of
the polynomial dual-number ring along the Laurent overlap. The result
concerns **actual sheaves of modules on that scheme**, not just the
ring-valued chart data.

Given an independently supplied sheaf and an isomorphism of each chart
pullback with the free line, the two frames determine an automorphism
of the free line on the overlap. By the affine mapping property this
automorphism is multiplication by a unique Laurent dual-number unit
`extractedTransition`. Taking one overlap weight to be this extracted
unit and the other to be 1 gives an isomorphism `reconstructLine` from
the independent module sheaf to the matching-pairs sheaf. The
construction uses the adjoint chart projection maps and detects the
isomorphism on opens subordinate to the cover. Both chart restrictions
are the original frame maps.

The signed connection comparison starts with an actual additive map
from the line sheaf to its form-target sheaf. With the two operators
given by regular chart coefficients, trivial reduction, the usual
signed overlap condition, and compatible frames for the form target,
`realize_presented` identifies that map with the glued connection.
The global horizontal square is deduced by projecting to both chart
sections; it is not an input. The rational regression reads coefficient
1 on the positive Laurent mode of the nonconstant mixed transition
from the actual sheaf.

The chart freeness and reduction data are assumptions here; this is
not a classification of arbitrary geometric line connections without
chosen chart frames. The [intrinsic comparison](GLCProjectiveKLineRealize.lean)
transports this result to the universal relative Kähler line on this
scheme. General stack, derived moduli and geometric Langlands comparisons
remain separate questions.
