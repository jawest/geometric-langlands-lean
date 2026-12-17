# Projective chart presentations and reduced frames

This builds on the reverse comparison on the explicitly glued dual-number
projective line. A `ProjectiveChart` consists of an actual chart pullback
identified with the associated sheaf of a projective module over the
polynomial dual-number ring, plus a coordinate on its reduction.
`projectiveChartOfQuotient` takes a reduced frame on the actual module quotient
P/IP. No free frame upstairs is supplied.

`inferredFrames` invokes the existing square-zero projective lifting theorem;
the lifted coordinate reduces to the specified quotient coordinate.
`reconstructProjective` then reconstructs the actual module sheaf from the
Laurent transition read in these lifted frames. For two lift choices,
`liftedReconstructionChange_chart` computes the actual restricted sheaf
isomorphism as multiplication by the existing module-theoretic ratio.
If both presentations compare with the same actual additive connection,
`actual_horizontal_change` proves that their canonical comparison is
horizontal.

The common chart scalar 1 + εc has the same overlap restriction in both
charts, fixes the reduced coordinate, and for c nonzero does not fix the
thickened origin frame or act as the identity on the actual affine sheaf.

The affine associated-module identification and projectivity remain
explicit inputs. There is no claim here that arbitrary sheaves on this
scheme automatically supply them, nor any intrinsic Kähler or derived
stack comparison.
