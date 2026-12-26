# From the checked outline to the geometric proof

The ordinary categorical outline now covers two separate ends of the
argument. In [Part I](https://arxiv.org/html/2405.03599v3#S1.SS6), the
vacuum orbit gives a conditional coarse adjoint; a bounded comparison
gives the lift on compact objects; and a restriction universal property
gives the global comparison. In [Part V](https://arxiv.org/html/2409.09856#S1.SS2),
the supported and open tests detect invertibility together, the tensor
description transports an invertible algebra unit, and conservativity
then gives the equivalence. The [dependency map](DEPENDENCIES.md) links
the individual checked statements. This is not a formalization of the
DG or geometric hypotheses of either part.

## Where to spend the next effort

1. **Make an enriched example work over a field.**
   [GLCMappingComplex.lean](GLCMappingComplex.lean) now constructs the
   scalar-linear mapping complex of two actual cochain complexes, using
   the pinned Mathlib differential, and checks the scalar-forgetting
   comparison. The contravariant/covariant bifunctor is checked, including
   chain-level pre- and post-composition. [GLCMappingSingle.lean](GLCMappingSingle.lean)
   constructs a degree −1 cycle that is not a boundary between two
   one-term complexes on a nonzero object, while degree-zero cochains
   vanish. It also specializes the cycle test to the ground field.
   [GLCMappingUnit.lean](GLCMappingUnit.lean) checks the natural chain
   isomorphism `HomComplex(R[0], G) ≅ G` by evaluation at one, for any
   commutative ring `R`. In degree `n`, the inverse sends an element
   of `Gⁿ` to the cochain that takes the free generator to that element.
   All other source components vanish and the source differential is zero.
2. **Test a derived mapping complex and extension.** The underived
   mapping complex does not descend through quasi-isomorphisms in both
   variables without appropriate models or resolutions. Establish the
   comparison for suitable sources rather than all source complexes.
   [GLCMappingUnitDerived.lean](GLCMappingUnitDerived.lean) proves
   preservation and reflection of target quasi-isomorphisms for
   `R[0]` and identifies the localized functor with the identity on
   Mathlib's ordinary derived category. It checks that the resulting
   natural isomorphism restricts to evaluation on presented complexes.
   [GLCMappingUnitHomology.lean](GLCMappingUnitHomology.lean) computes
   cohomology naturally in the target, compares with the cohomology
   functor on the ordinary localization, and realizes the field
   example's nonzero class in degree −1. This does not identify these
   groups with shifted morphisms or supply an enriched localization.
   [GLCFreeSourceHomotopy.lean](GLCFreeSourceHomotopy.lean) identifies
   maps from `R[0]` modulo chain homotopy with degree-zero cohomology:
   evaluation gives a cycle and homotopy gives exactly a boundary.
   The comparison is scalar-linear.
   [GLCFreeSourceDerivedHom.lean](GLCFreeSourceDerivedHom.lean) computes
   degree-zero ordinary derived morphisms out of `R[0]` by the same
   evaluation, naturally under postcomposition by derived morphisms of
   presented targets. Target fractions reduce the calculation to
   the homotopy comparison.
   [GLCFreeSourceShiftedHom.lean](GLCFreeSourceShiftedHom.lean) checks
   the comparison for every integer shift, including naturality for
   target chain maps, and transports the original negative-degree
   witness to a nonzero shifted derived morphism.
   [GLCFreeSourceGenerator.lean](GLCFreeSourceGenerator.lean) proves
   that shifted maps from the free source detect isomorphisms and
   zero objects of the ordinary derived category.
   [GLCExactColimitHomology.lean](GLCExactColimitHomology.lean) constructs
   the chain-level cohomology comparison with exact colimits, checks
   naturality and the colimit legs, and shows that exact colimits
   preserve objectwise quasi-isomorphisms. The module cases use AB4 for
   coproducts and AB5 for filtered colimits.
   [GLCDerivedCoproduct.lean](GLCDerivedCoproduct.lean) constructs
   coproducts in the ordinary derived category from exact coproducts
   in the coefficient category. Right fractions assemble the map out
   of the coproduct; for uniqueness, left fractions and componentwise
   null homotopies reduce to the chain-level universal property.
   [GLCFreeSourceCompact.lean](GLCFreeSourceCompact.lean) then proves
   cohomology preserves these coproducts, identifies the additive
   representable with underlying degree-zero cohomology, and verifies
   the usual coproduct criterion for compactness. Together with
   shifted detection this gives an ordinary triangulated compact
   generator.
   [GLCFieldCohomologyModel.lean](GLCFieldCohomologyModel.lean) constructs
   a homotopy equivalence from the zero-differential cohomology model of
   an arbitrary complex of vector spaces. It includes a direct chain
   retraction and proves that every acyclic complex over a field is
   contractible. The splitting choices are objectwise, not a natural
   chain-level comparison.
   [GLCFieldPerfect.lean](GLCFieldPerfect.lean) characterizes the perfect
   objects of the ordinary derived category over a field by bounded
   finite-dimensional cohomology. It constructs zero-differential finite
   free representatives with bounded rank support and recovers the rank
   profile uniquely from cohomology. A one-term rank-one example passes,
   while rank one in every degree fails perfectness.
   [GLCFieldBasisCoproduct.lean](GLCFieldBasisCoproduct.lean) shows that
   a graded basis gives a coproduct cocone of one-term fields with the
   universal property against arbitrary target complexes. Ordinary
   localization preserves the cocone. Thus every derived object over a
   field admits such a decomposition, and a perfect object admits one
   with finitely many summands.
   [GLCCoproductCompactness.lean](GLCCoproductCompactness.lean) proves
   the general finite-support criterion for additive coyoneda to preserve
   coproducts. It checks closure under retracts and finite coproducts, and
   shows that a compact source mapping into any coproduct factors through
   a finite subcoproduct.
   [GLCFieldCompactPerfect.lean](GLCFieldCompactPerfect.lean) proves that
   perfect objects of the ordinary derived category over a field are
   exactly the compact objects for small coproducts. The forward direction
   uses compact one-term fields and finite sums. For the converse, finite
   support of the identity makes the object a retract of a finite sum of
   one-term fields; bounded finite-dimensional cohomology passes to that
   retract. This completes the ordinary compactness test.
   [GLCDgComplexes.lean](GLCDgComplexes.lean) packages the actual linear
   mapping complexes into a dg model, with bilinear composition, units,
   associativity and the signed Leibniz rule. The full restriction to
   split field complexes includes by identity on every Hom complex.
   Every field complex is chain-homotopy equivalent to an object of that
   restriction. Its Hom differentials are zero, not its nonzero-degree
   Hom groups.
   [The strict cone test](GLCDgStrictCone.lean) realizes the two inclusions
   and the graded right projection in Mathlib's mapping cone. Projecting
   the differential of the left inclusion recovers the original map.
   In the split model this differential vanishes, so even a nonzero
   identity cannot have these strict data. This leaves cones up to
   homotopy open.
   [Mapping into the ambient cone](GLCDgMappingCone.lean) identifies
   the full Hom complex with the cone of postcomposition, naturally
   in the source. In degree `n`, the two components have degrees `n+1`
   and `n`. The differential takes `(a, b)` to `(-δa, φ ∘ a + δb)`.
   A degree −2 cochain in an iterated cone distinguishes the two signs.
   With binary biproducts, the comparison is a natural isomorphism on
   the arrow category of complexes. A strictly commuting square acts on
   the two coordinates by postcomposition with its left and right sides.
   In degree −1 the square from the identity to its negative with sides
   `−𝟙` and `𝟙` changes the shifted coordinate and preserves a nonzero
   second coordinate.
   [Mapping out of the ambient cone](GLCDgSourceCone.lean) gives the
   chain isomorphism `Hom(Cone(φ), K) ≅ Cone(φ*)[−1]`, where `φ*` is
   precomposition. In degree `n`, restrictions `a` and `b` of degrees
   `n−1` and `n` map to `(b, (−1)^(n−1) a)`. With binary biproducts,
   strictly commuting squares act contravariantly by their right and
   left sides in that order. For the identity cone on a graded line,
   a differential from degree −3 to −2 detects the sign over ℚ.
   For fixed `φ`, this comparison is a natural isomorphism in `K`.
   A map `g : K ⟶ L` acts by postcomposition on both coordinates via
   the shifted cone map of the square between the precomposition maps.
   On a graded line in degree −2, `g = −𝟙` sends `(b, −a)` to `(−b, a)`
   with both coordinates nonzero.
   With binary biproducts, the two actions give a natural isomorphism on
   `Arrow(C)ᵒᵖ × C` for the category `C` of cochain complexes. A square
   with sides `a` and `b`, together with a target map `g`, induces a
   single shifted cone map. Its two sides precompose by `b` and `a`,
   respectively, then postcompose by `g`. In degree −2 the square from
   `−𝟙` to `𝟙` with sides `(−𝟙, 𝟙)` and target map `−𝟙` takes
   `(β, −α)` to `(−β, −α)`.
   [The connective fiber](GLCConnectiveFiber.lean) takes the good
   truncation of `Cone(p)[−1]` for a cochain map `p : A → B` of modules.
   In coordinates `(a,h)`, with `h` minus the second cone projection,
   the differential is `(da, pa − dh)`. Degree zero consists of cycles.
   A chain map into the truncation of A and a chosen nullhomotopy of
   its composite with the truncated p lift uniquely to the fiber.
   [The based-path complex](GLCConnectivePullback.lean) is this fiber
   for the identity of B. It is acyclic and its projection has a
   section in each positive degree. Pulling this projection back along
   the truncated p gives the connective fiber of p.
   [The mapping-space comparison](GLCMappingFiber.lean) takes `p = φ*`
   over a field. It identifies the normalized chains of `Map(Cone(φ),K)`
   with this connective fiber, naturally in the opposite arrow and K
   when binary biproducts exist. Inverse Dold–Kan and the forgetful
   functor give strict pullbacks in simplicial modules and simplicial sets.
   The first leg is restriction along the cone inclusion. Normalization
   of the path leg recovers the specified nullhomotopy. The rational
   test above gives second projection `−b` and homotopy value `b ≠ 0`
   from chain degree 2 to 3.
   [Relative horn filling](GLCRelativeKan.lean) works for any map of
   simplicial vector spaces surjective on normalized chains in positive
   degrees. First fill the prescribed horn upstairs. The error downstairs
   has at most one nonzero face. Subtracting degeneracies moves this
   face to position zero. Lift the resulting normalized simplex and
   reverse the moves to correct the filler. No surjectivity on vertices
   is required.
   [The path projection](GLCMappingPathKan.lean) satisfies Mathlib’s
   `HomotopicalAlgebra.Fibration` by the positive-degree sections and
   the Dold–Kan counit. Base change gives the Kan fibration
   `Map(Cone(φ),K) → Map(G,K)`. The rational regression lifts the
   nonzero normalized H₁ witness through the path projection with
   zeroth face fixed to zero. Its other endpoint must be nonzero
   because a based lift would make the witness a Moore boundary.
   [Boundary filling](GLCPathBoundary.lean) uses acyclicity of normalized
   chains to extend every boundary in the path source, including
   dimension zero. Thus the terminal map satisfies
   `SSet.modelCategoryQuillen.I.rlp`.
   [Extension into based paths](GLCPathExtension.lean) proves the stronger
   lifting property against **all** simplicial monomorphisms. Graded maps
   into the connective fiber of the identity determine homotopy coordinates.
   Taking their boundary recovers the projection and gives a chain map.
   This reconstruction preserves any restriction that was already a
   chain map. Free modules and Dold–Kan transfer the construction to
   simplicial sets.
   [The resulting contraction](GLCPathContraction.lean) is a simplicial
   map `P × Δ[1] → P` from the identity to zero, constant on
   `{0} × Δ[1]`. The rational regression follows the nonzero vertex
   above along the contraction and checks that its track has distinct
   endpoints. Composing with the two path legs of the pullback gives
   a based simplicial nullhomotopy of the composite
   `Map(Cone(φ),K) → Map(G,K) → Map(F,K)`. Identification of this
   cylinder homotopy with the specified normalized chain homotopy
   in all degrees remains open.
   [The endpoint model](GLCEndpointPath.lean) uses Mathlib’s internal
   Hom `Y^Δ[1]` in simplicial sets. Take paths starting at zero by
   equalizing evaluation at 0 with zero, and pull evaluation at 1 back
   along `Map(G,K) → Y = Map(F,K)`. For the connective path projection
   `p : P → Y` and contraction `H`, the path `p(x) − p(H(x,t))` goes
   from zero to `p(x)`. This comparison preserves zero and commutes
   with reindexing the pullback over its source.
   [The signed prism](GLCPathPrism.lean) on free normalized chains
   uses the degeneracy at each cut with alternating sign. Its boundary
   is the final map minus the initial map, after accounting for the
   differential of the input. [Integrating the universal path](GLCPathInverse.lean)
   gives an inverse up to simplicial homotopy over `Y`. The two homotopies
   use the contraction of `P` and the minimum of two interval coordinates
   on standard paths. [Base change](GLCConeEndpoint.lean) gives explicit
   maps in both directions between `Map(Cone(φ),K)` and the endpoint
   fiber. Both maps preserve the basepoint, and both composites are
   simplicially homotopic to the identity over `Map(G,K)`. The rational
   test carries a path ending at the nonzero H₁ witness through the
   identity-cone comparison and back, checking its final edge exactly.
   [The path at a vertex](GLCConeTrack.lean) reads as
   `inl(φ) ≫ u` for a chain map `u : Cone(φ) → K`. In this formula
   `inl(φ)` is the degree −1 cochain whose differential is the composite
   of `φ` and the cone inclusion. The projected contraction contributes
   a minus sign, canceled by subtraction from the constant path.
   [The coherent triangle](GLCConeTriangle.lean) in the mapping nerve
   has edges `φ`, `inr(φ)` and zero. Its path is the Moore edge of
   `inl(φ)`. With a zero object, [the cocone](GLCConeCocone.lean)
   glues this triangle to the triangle through zero along their common
   diagonal, giving a simplicial square with all four edges checked.
   [Whiskering by a variable simplex](GLCConeCoconeMap.lean) gives
   a simplicial map into the endpoint fiber. It agrees with the
   endpoint comparison on every vertex, including the full prescribed
   path in the internal Hom. For the zero endomorphism of the rational
   line, the regression checks that the degree −1 witness survives
   with the positive sign even when the restriction of `u` is zero.
   In every degree `n`, [integrating the whiskered path](GLCConePrism.lean)
   leaves just the last simplex of the prism and the cut of lengths
   `n` and `1`. Its sign `(-1)^n` matches the shifted cone coordinate.
   Consequently `coconeMap ≫ endpointInverse = 𝟙 _` strictly, and the
   [relative simplicial homotopy](GLCConeRelative.lean) runs from the
   endpoint comparison to the cocone map over `Map(G,K)`. With target
   in degree −2 the regression distinguishes the cocone map from a
   constant map on an edge even though every vertex agrees.
   The [right mapping space](GLCRightMapping.lean) of the coherent
   nerve uses actual (n+1)-simplices with constant initial face at X
   and tip Y. [Reading](GLCRightFlags.lean) and [reassembling](GLCRightAssembly.lean)
   the mixed intervals identifies this space with compatible maps from
   path cubes into the enriched Hom. Prefixes in the constant face act
   trivially. The [direct comparison](GLCRightComparison.lean) sends an
   enriched simplex to a right mapping simplex by taking each path's
   greatest vertex before the tip. It is injective degreewise and
   commutes with precomposition and postcomposition.
   For simplicial modules over a field the comparison has a
   [natural simplicial retraction](GLCFlagRetraction.lean).
   [Append the full interval](GLCFlagCone.lean) to each path flag
   and [integrate the boundary recursively](GLCFlagIntegral.lean)
   with the sign of the last face. [Only the last facet](GLCFlagSection.lean)
   survives projection on embedded simplices. The resulting
   [normalized chain map](GLCFlagChains.lean) gives the retraction
   by Dold–Kan. For [complexes](GLCRightRetraction.lean) it commutes
   with both variables and reflects relative boundary fillings for
   data in the enriched image. The regression checks that the class
   1 in normalized H₁ for the rational line in degrees 0 and −1
   still has no normalized triangle filling in the right mapping space.
   The enriched Hom is a [strong deformation retract](GLCRightDeformation.lean)
   of the entire right mapping space. The homotopy goes from the
   reverse composite to the identity, fixes the enriched image at
   every time and commutes with whiskering in both variables.
   On a flag indexed by a set S, the [switch](GLCFlagSwitch.lean)
   uses the peaks indexed by S at time zero and the whole path at
   max S at time one. It [respects both prefix identifications](GLCFlagPrism.lean).
   [Sampling and applying the retraction](GLCFlagDeformation.lean)
   then gives a simplicial cylinder. The regression uses the nonconstant
   interval edge on the class 1 above.
   The [flag construction preserves pullbacks](GLCRightPullback.lean).
   For the cone, [the transported comparison](GLCRightCone.lean) is
   a simplicial homotopy equivalence over the right mapping space from
   G. Its target uses the flag construction applied to the enriched
   based paths.
   The [fixed-vertex cocone fiber](GLCSpanJoin.lean) for the span
   F → G, F → 0 uses pairs of actual (n+2)-simplices in the coherent
   nerve. They share the face omitting vertex 1, restrict to the span
   on vertices 0 and 1 and are constant at T on the final n-simplex.
   The comparison uses the simplicial opposite of this fiber, reversing
   the parameter ordinal to match the right mapping flags.
   [Mixed paths](GLCSpanRoutes.lean) [read off](GLCSpanRead.lean) each
   arm and its whole interval. [Subtracting the second interval](GLCSpanEndpoint.lean)
   gives a map to the flag model of the endpoint-path pullback.
   [Recovering the flags](GLCSpanUnroute.lean) and
   [assembling the enriched functors](GLCSpanAssembly.lean) gives
   [a section](GLCSpanSection.lean). The [interval coordinates determine
   both wings](GLCSpanExt.lean). The [extra path contracts](GLCSpanDeformation.lean)
   over the pullback, fixing this section.
   [Postcomposition of both square triangles](GLCSpanSquare.lean)
   is verified on all flags and all interval parameters.
   [The induced map](GLCSpanReverse.lean) from the actual right mapping
   space out of Cone(f) is a simplicial homotopy equivalence over the
   right mapping space from G. The identity recovers the original
   square. The rational regression detects the sign of the degree −1
   coordinate for a zero arrow.
   The [full span undercategory](GLCSpanUnder.lean) allows the final
   simplex to vary. For any cocone d at T, let M be the right mapping
   space from the cone square to d in that undercategory. Let B be the
   [endpoint-path pullback](GLCSpanPathFiber.lean) of squareMap at d.
   Its path starts at d and ends at the postcomposed square.
   The [comparison](GLCSpanUnderComparison.lean) is M → Ex B.
   An n-simplex of [Ex B](GLCSpanSubdivision.lean) is a map from the
   nerve of the nonempty subsets of [n] to B. The [mixed paths](GLCSpanMixed.lean)
   give [two wings](GLCSpanScene.lean) of a [cube of cocones](GLCSpanCube.lean).
   The empty subset reads d. On each nonempty flag, [splitting at any
   common vertex](GLCSpanSplit.lean) gives [postcomposition on both arms
   and both tracks](GLCSpanFactor.lean). The projection formula commutes
   with every ordinal map and [recovers the projected edge exactly on
   vertices](GLCSpanUnderVertex.lean).
   A [pointwise operation](GLCSpanMalcev.lean) x − y + z on the wings
   corrects the deformation to fix the image of squareMap. [Using min
   and max of the two interval parameters](GLCSpanContract.lean) gives
   a simplicial contraction of [B](GLCSpanFiberContraction.lean) and of
   [Ex B](GLCSpanExContraction.lean).
   [The full mapping space M also contracts](GLCSpanInitial.lean).
   The proof works directly in the undercategory. A
   [reconstruction theorem](GLCSpanRebuild.lean) builds both joined
   simplices from the tail map and the two arms and tracks, with
   their composition and endpoint constraints. For the cone, the
   [encoding](GLCSpanEncoding.lean) uses the endpoint inverse for the
   tail coordinate and [two lifted paths](GLCSpanResidual.lean) for
   the corrections. On [every subcube through a vertex](GLCSpanRecord.lean)
   both corrections vanish and the tail coordinate agrees with the
   actual projected map. The interval parameter [filters each subset](GLCSpanSelect.lean)
   and [switches the path lifts](GLCSpanMask.lean) on mixed flags.
   [Reassembly](GLCSpanTransfer.lean) commutes with all simplex maps.
   At time zero the result depends only on the prescribed target,
   and at time one it recovers the original morphism.
   Thus `ConeTrack.cone_right_contractible` verifies the right
   mapping space criterion for initiality of the cone square for
   **every** vertex of the full span undercategory. The rational
   split-cone test recovers scalar 1 on a nonconstant degree-one flag.
   The [full span undercategory is a quasicategory](GLCSpanUnderHorn.lean)
   for every ambient quasicategory. Its target projection has the
   lifting property against every inner horn. The proof [glues compatible
   faces](GLCSpanHornFaces.lean) to actual horn maps. For a parameter
   horn Λ[n,i], [joining a vertex](GLCSpanJoinLift.lean) gives
   Λ[n+1,i+1] relative to the opposite face. Joining an edge gives
   Λ[n+2,i+2] with both vertex joins prescribed and their common tail
   checked. Both wings use the same face 1. The [ordinal test](GLCSpanHornTest.lean)
   lifts a 3-horn over the chain 3 < 4 < 5 < 6 with distinct span edges.
   [`ConeTrack.cone_initial`](GLCSpanConeInitial.lean) combines the
   quasicategory theorem and the contractions for all target vertices.
   This proves initiality of the cone cocone by the right mapping space
   criterion. The pin has no dedicated initial-vertex predicate, so
   [`RightInitial`](GLCSpanHoInitial.lean) states both conditions explicitly.
   The same file reduces paths to edges using inner 2-horns and turns
   edges of the right mapping space into triangle relations.
   Thus `ConeTrack.cone_ho_initial` also supplies Mathlib's `IsInitial`
   in the ordinary homotopy category of the full undercategory.
   For the dual construction, [the shifted cone](GLCFiberCone.lean)
   of `f : F → G` is `Cone(f)[−1]` with projection π to F and
   degree −1 homotopy h given by minus the second projection.
   Its differential is π followed by f. For every source K,
   [maps into this object](GLCFiberMapping.lean) form a simplicial
   module pullback against the connective path projection for Map(K,G).
   [The coherent triangle](GLCFiberTriangle.lean) has edges π, f and
   zero. [Precomposing its path](GLCFiberPost.lean) gives a map
   to the endpoint-path fiber of Map(K,F) → Map(K,G). Only the
   [first prism simplex](GLCFiberPrism.lean) contributes, with cut
   lengths 1 and n. [On the rational line](GLCFiberSign.lean) an
   edge in the shifted second summand gives a two-simplex with
   normalized coefficient −1.
   [The comparison](GLCFiberEndpoint.lean) has a strict retraction
   and a reverse homotopy over Map(K,F). [On right mapping spaces
   of the coherent nerve](GLCFiberRight.lean) the target is the
   pullback along postcomposition by f against the flag model of
   the based path projection. The retraction and homotopy transport
   over the right mapping space into F.

   For the cospan F → G ← 0, a [fixed-source cone](GLCCospanFixed.lean)
   at K consists in degree n of two coherent (n+2)-simplices. Their
   first n+1 vertices form the constant simplex at K, their final
   edges are prescribed and they agree on the join with G.
   [The source projection](GLCCospanSource.lean) has exactly this
   simplicial set as its pullback at K. [Reflecting path flags](GLCCospanReflection.lean)
   identifies the reversed coherent nerve with the nerve of the
   enriched opposite, without a duality assumption on complexes.
   In the resulting span coordinates, [subtracting the path on the
   zero branch](GLCCospanEndpoint.lean) gives a based endpoint path.
   [Reconstruction](GLCCospanSection.lean) and [contraction of the
   extra path](GLCCospanDeformation.lean) give a [simplicial homotopy
   equivalence](GLCCospanEquivalence.lean) from the right mapping
   space K → Cone(f)[−1] to the fixed-source cone space over maps
   K → F. [The two triangles](GLCCospanSquare.lean) share the zero
   diagonal. [The comparison](GLCCospanAction.lean) precomposes both
   arms and both interval paths on all mixed flags and sends the
   identity to this square. [A nondegenerate edge](GLCCospanSign.lean)
   of cones on the rational line recovers the signed two-simplex above.

   [The full cone category](GLCCospanFull.lean) allows the common
   source block to vary. [Reflection](GLCCospanOver.lean) reverses
   the horn index and gives the full span category in the enriched
   opposite. [Incoming mapping spaces](GLCCospanLeft.lean) use right
   maps in the simplicial opposite. In the original orientation the
   first vertex is the given cone and the final face is constant at
   the signed square. [The flag comparison](GLCCospanDirection.lean)
   keeps the order of the inclusions of paths.
   [Pinching on the subdivision](GLCCospanIncoming.lean) gives a
   [simplicial map](GLCCospanPinch.lean) into Ex of the path fiber of
   the fixed-source comparison at the given cone. Time 0 recovers
   that cone and time 1 precomposes the signed square by the projected
   arrow. [Both the path fiber and its Ex](GLCCospanFiberContraction.lean)
   admit contractions.

   For a contraction on incoming maps themselves, [record](GLCCospanRecord.lean)
   the arm and two paths of each simplex, [lift](GLCCospanResidual.lean)
   and [encode](GLCCospanEncoding.lean) their differences, and
   [deform the flags](GLCCospanSweep.lean) relative to the prescribed
   end. [Reconstruction](GLCCospanTransfer.lean) gives an actual
   [simplicial cylinder](GLCCospanContract.lean).
   [`fiber_terminal`](GLCCospanTerminal.lean) proves the full cone
   category is a quasicategory and the signed square is right-initial
   in its simplicial opposite. This is the incoming mapping space
   criterion for terminality. The [rational-line edge](GLCCospanRegression.lean)
   remains nondegenerate in the full category with signed coefficient −1.

   **Rotation of the chosen square.** For `f : F → G` and
   `g = inr f : G → Cone(f)`, the [chain comparison](GLCRotationChain.lean)
   `F → Cone(g)[−1]` has components `(f, −inl f)`. It has a strict
   retraction and an explicit homotopy on the other composite. The
   negative second projection recovers `inl f` exactly. In the
   [coherent nerve](GLCRotationNerve.lean) both inverse triangles
   exist and precomposition takes the fiber track to the cofiber
   track. A [whiskering tetrahedron](GLCRotationWhisker.lean) and its
   zero-side partner share the same face. Gluing gives an
   [edge in the full cone category](GLCRotationFull.lean) from the
   two triangles of the initial cocone to the terminal fiber cone.
   Its projection is an equivalence in the mapping nerve. For the
   [zero endomorphism of the rational line](GLCRotationSign.lean)
   the raw component reads −1 and the recovered loop reads +1.

   **The canonical square is also a pullback.** The [source
   projection](GLCCylinderPointwise.lean) reflects equivalences
   for every edge of the full cone category on `G → Cone(f) ← 0`.
   The [outer two-horn lift](GLCCylinderOuter.lean) prepends
   vertices, turning the missing face into an inner face. [Two
   lifts](GLCCylinderReflect.lean) give an inverse in the homotopy
   category and a retraction triangle upstairs.

   To transport terminality, use the [left fibration](GLCCylinderSlice.lean)
   of simplices with a fixed leading vertex. A [staircase
   subdivision](GLCCylinderStair.lean) of each [prism](GLCCylinderPrism.lean)
   gives [one left horn per step](GLCCylinderLift.lean).
   [Relative cylinder lifting](GLCCylinderRelative.lean) then works
   over arbitrary simplicial sets. [Two relative squares](GLCCylinderSquare.lean)
   [transport contractions along the retraction](GLCCylinderRetract.lean).
   [Reversing both the parameter and the interval](GLCCylinderTerminal.lean)
   gives contractions of the incoming mapping spaces in the original
   orientation.

   [`canonical_square`](GLCCylinderPullback.lean) proves initiality
   as a cocone and terminality as a cone for the same two coherent
   triangles. [The rational regression](GLCCylinderTest.lean) checks
   the nondegenerate loop in the terminal cone itself.

   **The canonical fiber square is also a pushout.** For the fiber
   projection π, the [comparison from Cone(π)](GLCFiberRotationChain.lean)
   to the original target is a chain-homotopy equivalence. Its two
   components are the signed trace and the original arrow. The
   [postcomposition tetrahedron](GLCFiberRotationPost.lean) sends
   the [cofiber track to the fiber track](GLCFiberRotationNerve.lean).
   Together with the zero side it gives an [edge in the full span
   undercategory](GLCFiberRotationFull.lean) whose endpoint recovers
   both triangles of the original simplicial square.

   For any fixed span in the mapping nerve, an edge of cocones whose
   tip is invertible in the homotopy category [transports
   initiality](GLCFiberRotationTransfer.lean) from its source to its
   target. Applying this to the comparison gives
   [`FiberRotation.canonical_square`](GLCFiberRotationPushout.lean).
   The [rational test](GLCFiberRotationTest.lean) reads the actual
   initial cocone's track on the unnegated second summand and finds
   −1. Both endpoints are zero.

   **Apex tests for coherent squares.** For a simplicial map
   `Δ[1] ⊗ Δ[1] → mappingNerve k`, [restrict to its two triangles](GLCSquareVertices.lean).
   The resulting vertices in the full undercategory and overcategory
   retain the path data. [Initiality and terminality](GLCSquareTransfer.lean)
   are invariant in both directions along edges with invertible apex.
   The [opposite homotopy category calculation](GLCSquareOpposite.lean)
   tests the source edge in the original orientation.

   Fix any span with a known pushout. For every other square with
   that span, [two tetrahedra](GLCSquareComparison.lean) comparing
   the squares exist. They share face 1, including the homotopy
   along the diagonal. Dually, for a known pullback of a fixed cospan
   the tetrahedra share face 2. [Both restrictions give the same
   apex edge](GLCSquareFaces.lean). For any such comparison the other
   square is [universal exactly when that edge is invertible](GLCSquareCriterion.lean)
   in the homotopy category. For complexes of vector spaces this is
   [equivalent to a quasi-isomorphism](GLCSquareField.lean) of the
   actual apex chain map. The [canonical squares](GLCSquareCanonical.lean)
   provide reference squares for spans and cospans with a zero leg.

   The [rational family](GLCSquareLoop.lean) keeps the four outer
   edges and the diagonal edge fixed and varies a loop with coefficient
   `t`. The [target comparison](GLCSquarePost.lean) [rescales the
   shifted summand](GLCSquareScale.lean) of the zero cone, while the
   [source comparison](GLCSquarePre.lean) rescales the rational line.
   Both universal properties hold exactly for `t ≠ 0`.

   For any two chain maps `f : B ⟶ A` and `g : B ⟶ C`, assume the
   binary biproduct and the homotopy cofiber of the [signed map](GLCSignedSpanLinear.lean)
   `(f, −g) : B ⟶ A ⊞ C` exist. The [reference square](GLCSignedSpanSquare.lean)
   uses the two inclusions into its cone. Its diagonal is the composite
   through `C`. The right triangle has constant track and the left adds
   the degree −1 cone inclusion to that constant track.

   [Postcomposition](GLCSignedSpanPost.lean) respects this formula in
   every degree. To [record](GLCSignedSpanRecord.lean) a simplex of an
   outgoing right mapping space, [pack both arms](GLCSignedSpanFrame.lean)
   into a map out of the biproduct and subtract the right endpoint from
   **both** tracks. The translated endpoints are the signed difference
   and zero. [Reconstruction](GLCSignedSpanTransfer.lean) adds back the
   right endpoint after the deformation. The resulting [contraction and
   initiality](GLCSignedSpanInitial.lean) prove the pushout property in
   the full span undercategory and supply an apex comparison for every
   square on this span. The [rational test](GLCSignedSpanTest.lean)
   checks legs of coefficients 1 and 2, signed coordinates 1 and −2,
   and normalized triangle coefficients 1 and 0.

   Dually, given `i : A ⟶ Y` and `j : C ⟶ Y`, take the [difference
   map](GLCSignedCospanLinear.lean) `d : A ⊞ C ⟶ Y` with components
   `i` and `−j`. Assume this biproduct and the homotopy cofiber of
   `d` exist. The [reference cone](GLCSignedCospanSquare.lean) has
   source `Cone(d)[−1]`. Both triangles start from the composite
   through `C`. The first adds the negative cone projection and the
   second has constant track. [Reflection and precomposition](GLCSignedCospanPost.lean)
   keep the interval coordinate and evaluate both triangles on every flag.

   The [incoming left mapping space](GLCSignedCospanIncoming.lean) in
   the full cone category identifies with the right mapping space out
   of the reflected cone. Its underlying arrow goes from the varying
   source to `Cone(d)[−1]`. [Packing](GLCSignedCospanFrame.lean) the
   two arms and translating both tracks by the right endpoint lets us
   [record](GLCSignedCospanRecord.lean) and [reconstruct](GLCSignedCospanTransfer.lean)
   the reflected simplices through the [contraction](GLCSignedCospanContract.lean).
   This proves [terminality and the pullback property](GLCSignedCospanTerminal.lean).
   The [rational regression](GLCSignedCospanTest.lean) checks legs
   1 and 2, signed components 1 and −2, and track coefficients −1 and 0
   evaluated on the unnegated cone summand.

   Reading the [boundary](GLCSignedCospanBoundary.lean) of any coherent
   square of field complexes supplies [two apex comparisons](GLCSignedCospanField.lean).
   The map from the reference pushout tests the pushout property by
   quasi-isomorphism. The map to the reference pullback tests the
   pullback property by quasi-isomorphism.
   [SquareTotal.pushout_iff_pullback and apex_quasi_iff](GLCSquareTotalApex.lean)
   prove that every such square is a pushout exactly when it is a
   pullback, and that the two tests agree for any comparison witnesses.

   Write the two routes as `X → A → Y` and `X → B → Y`, with arrows
   `f, i` and `g, j`. [Reading both triangles](GLCSquareTotalCell.lean)
   gives a degree −1 cochain `H` equal to the lower track minus the
   upper track, with `δH = i ∘ f − j ∘ g`. For `p = (f,−g)`, `q = (i,−j)`
   and `s = diag(1,−1)`, this boundary is `q ∘ s ∘ p`.
   The [apex maps](GLCSquareTotalSigns.lean) are
   `out : Cone(p) → Y` and `into : X → Cone(q)[−1]`.
   Their [chain isomorphism](GLCSquareTotalIso.lean)
   `Cone(into) ≅ Cone(out)[−1]` gives the [quasi-isomorphism
   criterion](GLCSquareTotalCriterion.lean). A [mapping-space
   triangle](GLCSquareTotalBridge.lean) supplies the [comparison
   tetrahedra](GLCSquareTotalTetra.lean) while retaining the original
   diagonal and both tracks. The [rational regression](GLCSquareTotalTest.lean)
   fixes all five edges. Tracks `t,u` give coefficient `t−u`, so both
   properties hold for `1,2` and both fail for `1,1`.

   The [zero complex](GLCStableZero.lean) gives an initial and terminal
   vertex. For every complex T, the right mapping space from zero to T
   and the incoming mapping space from T to zero are terminal simplicial
   sets. The incoming proof identifies the reversed nerve with the nerve
   of the opposite simplicial category.

   The project-local [StableSquare.Criterion](GLCStableCriterion.lean)
   records the square formulation of stability. The theorem
   `StableSquare.criterion` proves its hypotheses for the coherent nerve
   of field complexes with the specified zero vertex. These are the
   quasicategory condition, initiality and terminality of zero, pushouts
   for every pair of edges with common source, pullbacks for every pair
   with common target, and agreement of the two properties on every
   coherent square. The universal properties use mapping-space contractions
   in the full categories of cocones and cones.

   For [finite families](GLCStableFinite.lean), the projections and
   inclusions of one chain biproduct give product cones of right mapping
   spaces on the two sides. [Lifting through compatible path families](GLCStableFan.lean)
   proves these are limits in simplicial sets. The theorem
   `StableSquare.finite_vertices` expresses both comparisons by whiskering
   for any finite family of nerve vertices, including the empty family.
   The [rational test](GLCStableTest.lean) recovers a nondegenerate loop
   from the degree-zero line to its zero endomorphism's cone by projection
   and by restriction, each with a zero summand.

   The pin provides `SSet.Quasicategory` but no native stability interface.

   For an arbitrary diagram `d : K → S`, [Cocones.under](GLCCoconeSpace.lean)
   encodes maps from `K ⋆ Δ[n]` extending d. An n-simplex specifies an
   apex simplex and, over each p-simplex of K, a mixed simplex of dimension
   p+n+1. [The two ordinal blocks](GLCCoconeOrdinal.lean) encode all
   restrictions. Both pure faces are prescribed, and the explicit apex
   survives even when K is empty. [Cocones.pullback](GLCCoconeGlue.lean)
   sends a pushout of indexing simplicial sets to a pullback of cocone
   simplicial sets. In particular `attach` handles adjoining a simplex
   along its boundary. [Cocones.attach_maps](GLCCoconeMaps.lean) gives
   the corresponding strict pullback of right mapping spaces at any two
   specified cocones.

   For a simplex diagram `Δ[p] → S` in a quasicategory, [evaluation on
   the top simplex](GLCCoconeSimplex.lean) reduces inner horns to iterated
   décalage. The canonical cocone repeats the last diagram vertex.
   [Collapsing an initial segment](GLCCoconeSlide.lean) with the [final
   endpoint fixed](GLCCoconeSweep.lean) contracts its outgoing right
   mapping spaces. Thus [Cocones.simplex_colimit](GLCCoconeInitial.lean)
   proves initiality in the full cocone simplicial set. The [rational
   triangle](GLCCoconeTest.lean) is nondegenerate and has track coefficient 1.

   [Boundary restriction](GLCJoinLiftRestriction.lean) lifts every horn
   with missing face before the last, including the first outer horn.
   For a diagram on a simplex of dimension `p`, the missing parameter
   face `i` of dimension-`n` horn data becomes the inner face `p+1+i`
   of the joined simplex of dimension `p+1+n`. This also handles an
   empty diagram boundary. [Appending a fixed target](GLCJoinLiftRight.lean)
   gives all horn lifts on right mapping spaces. For any attachment
   `P = K ∐_{∂Δ[m]} Δ[m]`, [Lifting.mapping_square](GLCJoinLiftAttachment.lean)
   exhibits the right mapping space as a pullback along a Kan fibration
   and proves the projection to the old mapping space is a Kan fibration.
   The glued cocone simplicial set is a quasicategory whenever the old
   one is and the ambient simplicial set is a quasicategory.

   For a [doubled simplex](GLCJoinLiftDouble.lean) with the same diagram
   on both copies, injectivity of boundary restriction in every degree
   makes the fold an isomorphism on cocone spaces. This holds in the
   coherent nerve when maps from the first vertex are degreewise unique
   if they exist. [Two parallel arrows](GLCJoinLiftTest.lean) from zero
   to the rational line have that line as colimit. In contrast, the
   [two triangles with different tracks](GLCCoconeAttachment.lean) have
   identical boundaries yet their chosen last cocones cannot both
   restrict from one cocone, even though the lifting results apply.

   [Restriction along any monomorphism](GLCAssembleRestriction.lean)
   now lifts every non-final horn. The [tip projection](GLCAssembleTarget.lean)
   has the same property for every indexing simplicial set, so any
   diagram in a quasicategory has a quasicategory of cocones.
   [Anchored boundary extension](GLCAssembleInitial.lean) follows from
   the existing right mapping-space contractions. The proof reverses
   the boundary, slices at the leading vertex, and uses
   [induction on dimension](GLCAssembleInduction.lean). Only the fiber
   at the last vertex needs to have the extension property.

   For a pushout of shapes K ← R → L with R → L monic, choose colimit
   cocones on all three pieces. Initiality over R supplies edges to
   the two restrictions. Their apexes form a span. The [comparison
   space](GLCAssembleBridge.lean) records the two maps out of the
   chosen cocones and two triangles over R with the same diagonal.
   Both projections lift boundaries in every degree, one towards
   [cocones on the apex span](GLCAssembleSpan.lean) and one towards
   [cocones on the glued diagram](GLCAssembleGlued.lean).
   The resulting [transfer of contractions](GLCAssembleContract.lean)
   proves [Comparisons.assemble](GLCAssemblePushout.lean). It preserves
   the actual apex and both triangles of the specified pushout square.

   [Assembly.finite_colimit](GLCAssembleFinite.lean) proves that an
   initial vertex and pushouts suffice for diagrams indexed by K with
   `Finite (Σ n, K.nonDegenerate n)`. Each stage attaches finitely many
   simplices by [boundary pushouts](GLCAssembleAdjoin.lean), allowing
   identifications of faces. The previous stage already exhausts each
   such [boundary](GLCAssembleDimension.lean). The specialization
   `Assembly.field_colimit` uses the coherent nerve of field complexes.
   In the [two-triangle regression](GLCAssembleTest.lean), the glued
   diagram has a colimit despite the incompatibility of the chosen
   local last cocones.

   For the dual construction, an n-simplex of [the full cone space](GLCDualSpace.lean)
   records the source and all mixed simplices of Δ[n] ⋆ K. Reversing the
   two blocks identifies its opposite with [the cocone space of the
   reversed diagram](GLCDualCompare.lean). This respects the tip,
   restriction to subdiagrams, and incoming mapping spaces. Reversal
   preserves the [finite indexing condition](GLCDualIndex.lean).
   [Cones.finite_limit](GLCDualFinite.lean) therefore gives terminal
   cones with explicit incoming mapping-space contractions in any
   quasicategory with a terminal vertex and pullbacks.

   For the same pushout of shapes, the [two comparison edges](GLCDualGlue.lean)
   point from the restricted cones into the limit on R. The [assembled
   cone](GLCDualApex.lean) has the prescribed pullback apex. Reflecting
   the [square](GLCDualSquare.lean) across the anti-diagonal preserves
   the lower and upper tracks in order. The [rational tests](GLCDualTest.lean)
   distinguish the sign 1 − 2 = −1 from cancellation and detect distinct
   mixed tetrahedra in the limit cone over the two triangles.

   The project-local theorem [Cones.field_criterion](GLCDualFinite.lean)
   combines a zero vertex, limits and colimits for all same-universe
   indexing simplicial sets with finitely many nondegenerate simplices,
   and pushout iff pullback for every coherent square in the field-complex
   nerve.

   [PerfectNerve.nerve](GLCPerfNerve.lean) is the full simplicial subset
   on complexes with bounded finite-dimensional **cohomology**. The
   [vertex test](GLCPerfObjects.lean) allows unbounded representatives.
   In particular the rational line in every degree with zero differential
   fails the test, while its identity cone passes despite having nonzero
   terms in every degree. [PerfectNerve.derived and compact](GLCPerfCohomology.lean)
   identify this predicate with ordinary derived perfectness and with
   preservation of small coproducts by additive Hom out of the object.

   The [inclusion](GLCPerfFull.lean) induces [isomorphisms of right
   mapping spaces](GLCPerfMaps.lean). Fullness also holds for the
   [span cocone and cospan cone categories](GLCPerfJoined.lean), giving
   [transfer of the universal vertices](GLCPerfTransfer.lean).
   The long exact cohomology sequence gives [closure](GLCPerfClosure.lean)
   under the cone of the signed span map and the shifted cone of the
   signed cospan map. These [actual squares](GLCPerfSquares.lean) work
   for every compatible pair of edges. Moreover, [every ambient
   universal square](GLCPerfReplete.lean) on such legs factors through
   the inclusion with both tracks intact. The [rational tests](GLCPerfTest.lean)
   check legs 1 and 2, signed coordinates 1 and −2, and lower track
   coefficients 1 for the pushout and −1 for the pullback.

   [PerfectNerve.finite](GLCPerfCriterion.lean) proves the same project-local
   finite-diagram criterion with the zero complex. Inclusion preserves
   and reflects both square universal properties.

   [FieldStages.stages](GLCStagePresentation.lean) chooses a homogeneous
   basis of the cohomology of an arbitrary complex X. A finite subset
   indexes a coproduct of one-term fields, with one summand for each
   selected vector in its own degree. Each stage defines a vertex of
   the perfect nerve. The [transition maps](GLCStageFinite.lean) include
   the same summands, and the coordinate projections split the maps
   into the [union](GLCStageBasis.lean). This is an ordinary filtered
   colimit of complexes with a degreewise exhaustion theorem. Its point
   is the zero-differential cohomology model of X.

   Composing with the chosen chain homotopy equivalence gives a cocone
   with point X. [FieldStages.strict_iff](GLCStageStrict.lean) proves
   this cocone is a colimit in complexes exactly when X has zero
   differential. It always gives an ordinary colimit in the homotopy
   category and the derived category. The [proof](GLCStageColimit.lean)
   uses preservation of the relevant coproducts. Over a field the
   [homotopy quotient](GLCStageLocalization.lean) supplies a localization
   with small Hom types.

   [Maps from perfect complexes](GLCStageFactor.lean) factor through a
   stage up to chain homotopy. Equality of two classes is detected at
   the union of the two supports. Maps from complexes with bounded
   finite-dimensional terms into the split model factor strictly.
   [FieldStages.perfect_iff_preserves](GLCStageDetect.lean) tests
   perfectness by ordinary Hom in the homotopy category preserving this
   family of presentations. The [rational tests](GLCStageTest.lean)
   cover the line in every degree and its contractible identity cone.

   For a source A with bounded finite-dimensional terms, the
   [ordinary filtered colimit](GLCSimplexStageColimit.lean) of the
   simplicial mapping modules from A to the finite stages is the
   mapping module from A to the split model of X. The
   [comparison isomorphism](GLCSimplexStageNatural.lean) is natural
   under precomposition. Each cochain has a [common finite support
   across its coordinates](GLCSimplexStageSupport.lean). The stage
   retraction respects cycles in good truncation, then inverse
   Dold–Kan preserves the colimit. Every simplex lifts to some finite
   stage. For any source, equality is detected at the union of the
   two stages in every simplicial dimension.

   If only the cohomology of A is bounded and finite-dimensional,
   [Mapping.perfect_transport](GLCSimplexStageDescent.lean) gives a
   simplicial homotopy equivalence on underlying simplicial sets for
   the same comparison. The [inverse](GLCSimplexStageTransport.lean)
   uses the split representative of A. Both homotopies arise from
   the same [endomorphism edge](GLCSimplexStageCylinder.lean) and
   commute with the comparison. The [rational examples](GLCSimplexStageTest.lean)
   distinguish the two conclusions. A nondegenerate edge from the
   degree-zero line lifts. An edge from the contractible identity
   cone of the line in every degree sees infinitely many coordinates
   and has no finite-stage lift.

   In the outgoing direction, [Outgoing.stageIso](GLCOutgoingStages.lean)
   identifies Map(model X,T) with the ordinary inverse limit of the
   mapping modules Map(stage S,T). No finiteness or differential
   condition on T is needed. Each projection is restriction along the
   corresponding inclusion, and the isomorphism is natural in T.
   Compatible simplices glue uniquely in every dimension. The proof
   [assembles graded maps](GLCOutgoingGraded.lean) by the colimits of
   the source terms, [checks the cycle condition](GLCOutgoingChains.lean)
   at degree zero, and [passes to simplicial modules](GLCOutgoingLimit.lean)
   by inverse Dold–Kan.

   [Outgoing.cellIso](GLCOutgoingCells.lean) gives the
   [product](GLCOutgoingProduct.lean) of maps from the individual
   one-term fields. A finite stage detects exactly its own cells. In
   the [rational regression](GLCOutgoingTest.lean), a global edge has
   nondegenerate coordinates on every cell. Each finite stage sees the
   same restriction from a different edge supported on that stage.
   This is consistent with the earlier finite factorization theorem,
   where the filtered diagram varies in the target.

   The [restriction maps](GLCOutgoingHorn.lean) split and lift all
   horns. The [matching map](GLCOutgoingMatching.lean) from each stage
   to the limit over all its strict predecessors also splits and is a
   Kan fibration after forgetting to simplicial sets. For two or more
   cells the [proper substages](GLCOutgoingBoundary.lean) already
   recover the stage, so that matching map is an isomorphism. The
   ordinary limit and matching cones remain limiting on underlying
   simplicial sets.

   [BK.strict_comparison](GLCBKComparison.lean) proves that the
   canonical map from this strict inverse limit to the explicit
   Bousfield–Kan homotopy limit is a simplicial homotopy equivalence.
   Put J = Finset(vectors X)ᵒᵖ and let D be the diagram of underlying
   Kan mapping spaces into T. In the [end model](GLCBKEnd.lean) an
   n-simplex is a natural transformation W × Δ[n] → D, where W(s)
   is the nerve of J/s. A flag over s consists of descending finite
   supersets of s. The augmentation is constant along those flags.

   The [singleton decomposition](GLCBKDecomposition.lean) identifies
   the family with independent maps W({j}) × Δ[n] → Map(cell j,T).
   [Evaluation](GLCBKRetraction.lean) at the identity of each singleton
   recovers the strict product. The identity is terminal in its
   overcategory. The [flag contraction](GLCBKFlags.lean) and
   [parameter prism](GLCBKPrism.lean) give a
   [strong deformation retraction](GLCBKContraction.lean), natural
   [in the target](GLCBKNatural.lean). The cylinder fixes strict
   families and preserves the recovered coordinates. In the
   [unbounded rational example](GLCBKTest.lean), a vertex outside
   the strict image moves along a nondegenerate edge. Probing on
   larger flags recovers a prescribed nondegenerate edge at every
   basis label.

   The [strict stage diagram](GLCWeightDiagram.lean) in the actual
   coherent nerve now has an all-dimensional [comparison](GLCWeightComparison.lean)
   from its fixed-target cocone fiber to the Bousfield–Kan end, with
   a [simplicial section](GLCWeightAssemble.lean). The parameter in
   the join is in its original order. For each label, the descending
   flag of supersets is read backwards as a string of inclusions.
   A [mirrored path](GLCWeightMirror.lean) visits the same nested
   subsets in both blocks, in opposite orders. After restriction
   to that basis label and flag integration, [signed reversal](GLCWeightSign.lean)
   multiplies normalized chains by (−1)^(n(n+1)/2). Reversing twice
   gives the [identity](GLCWeightTwice.lean), including degeneracies.

   Conversely, nested mixed paths determine a growing last base
   vertex and a shrinking first parameter vertex. Their [cuts](GLCWeightCuts.lean)
   read backwards supply a descending flag and a parameter simplex
   [for evaluation](GLCWeightEvaluate.lean). The resulting enriched
   functor has the specified pure faces. [Retraction](GLCWeightRetraction.lean)
   proves that comparison after this section recovers every weighted
   family exactly. On the [canonical cocone](GLCWeightCanonical.lean)
   all mixed maps are the actual stage inclusions, and the comparison
   gives the strict augmentation of the identity. The [rational test](GLCWeightTest.lean)
   detects a nondegenerate internal edge even with constant parameter.

   The [two-cut prism](GLCSweepSwitch.lean) deforms a mixed path
   from its full flag to its endpoints and the two cuts at each
   selected index. The first parameter vertex of the path determines
   when to switch. This gives a [simplicial homotopy](GLCSweepEnd.lean)
   on the fixed-target join fiber from the identity to the composite
   of comparison followed by section. An [affine correction](GLCSweepOver.lean)
   subtracts the projected motion so the Bousfield–Kan family stays
   constant throughout. The homotopy fixes the entire section,
   including every degeneracy of the canonical cocone. On a
   [rational two-simplex](GLCSweepTest.lean) two mixed paths with
   identical cuts initially read a nonzero degree −2 cochain and
   zero, respectively. After the deformation they agree at every label.

   Combining the prism with the [Bousfield–Kan contraction](GLCSweepContract.lean)
   gives a deformation retraction onto the strict families. For every
   target, [mapping_out](GLCSweepReadout.lean) compares the coherent
   nerve's right mapping space out of the split representative with
   this fixed-target cocone fiber by explicit simplicial homotopy
   inverses. On a chain map the forward map gives its cocone, and
   on all mixed paths the strict formula uses enriched composition
   with the stage inclusion and signed parameter reversal.

   For this finite-subset diagram, the [canonical cocone is initial](GLCApexLiftInitial.lean)
   in the full join-defined cocone category. Its apex is the split
   representative. Thus the filtered poset of [perfect stages](GLCStagePresentation.lean)
   presents this representative as a coherent colimit under the project's
   right mapping-space criterion.

   The [slice section](GLCApexLiftExtension.lean) collapses the stage
   block to the leading vertex and precomposes with each inclusion.
   Reflection turns left maps into right maps in the opposite nerve.
   The [reflected cut](GLCApexLiftPaths.lean) reverses the first
   parameter cut, giving [exact agreement](GLCApexLiftStrict.lean)
   with the signed strict family on the outgoing face. Relative square
   lifts [straighten](GLCApexLiftStraighten.lean) the projection and
   [contract](GLCApexLiftRelative.lean) the slice over strict targets.
   An affine [retraction triangle](GLCApexLiftTransfer.lean) transfers
   this to each target cocone. Boundary lifting then contracts the
   actual outgoing right mapping spaces.

   The [endpoint comparison](GLCApexLiftComparison.lean) sends a right
   map to its apex map and a path from the specified target cocone to
   the image of that map under `Sweep.toCocones`. Its forward projection
   is exact. The path uses a chosen contraction, with the [center](GLCApexLiftCenter.lean)
   lifted at a prescribed apex. The inverse is constant at that center
   and the two homotopies are ordinary simplicial homotopies. For the
   [rational target](GLCApexLiftTest.lean) outside the strict image,
   every resulting vertex path is nondegenerate.

   The [transported cocone](GLCRepColimit.lean) presents every field
   complex `X` itself. An [edge of the full cocone category](GLCRepEdge.lean)
   projects to the quasi-isomorphism from split cohomology to `X`.
   [Transport of initiality](GLCRepTransfer.lean) uses lifted triangles
   and contractions in that category. On every mixed interval the
   resulting leg is the stage inclusion followed by the chosen map to
   `X`. The indexing poset and its diagram of perfect stages stay fixed.

   For a source `A`, take the [ordinary simplicial-set colimit](GLCRepUnion.lean)
   of the right mapping spaces from `A` to these stages. Each simplex
   is a compatible family on [finite path cubes](GLCRepFinite.lean),
   so [one stage](GLCRepSupport.lean) suffices for the entire family.
   On each stage the comparison into the right mapping space from `A`
   to `X` is whiskering by the prescribed leg. For perfect `A` this
   comparison has a [simplicial homotopy inverse](GLCRepRight.lean).
   Conversely, [testing these presentations](GLCRepCriterion.lean)
   characterizes perfect sources. The identity of `A` must factor up
   to homotopy through a perfect stage of its own presentation.

   The [rational example](GLCRepTest.lean) adds an unbounded contractible
   summand to the degree-zero line. Its identity survives up to homotopy,
   and it passes the mapping tests even though its cocone fails the
   strict chain-complex colimit criterion. The zero-differential object
   with a rational line in every degree fails the mapping tests.

   This comparison uses the ordinary filtered colimit of simplicial
   sets on the mapping side. Identifying it by a coherent universal
   property in spaces and extending the tests to arbitrary filtered
   diagrams remain separate steps.

   **Arbitrary discrete diagrams.** Let `F : J → Ch k` with the labels
   and the field in the same universe. The [ordinary direct sum](GLCSumProduct.lean)
   with its [actual summand inclusions](GLCSumLegs.lean) gives a coherent
   coproduct, including for an empty or infinite family. The diagram
   uses the constant simplicial set on the lifted labels.

   There is a stronger [isomorphism of full cocone simplicial sets](GLCSumIso.lean)
   over the ambient nerve. It identifies a cocone on the single direct
   sum with a cocone on the family. The [forward map](GLCSumSlice.lean)
   precomposes every mixed interval by the appropriate inclusion.
   The [inverse](GLCSumCombine.lean) uses the product decomposition of
   outgoing mapping modules to assemble compatible paths, preserving
   the entire parameter simplex. This carries initiality of the identity
   cocone to the stated coproduct.

   For each target cocone, the [outgoing right mapping space](GLCSumActual.lean)
   contracts. Its [endpoint-path comparison](GLCSumFiber.lean) is a
   simplicial homotopy equivalence to the path fiber of the
   [right mapping-space product](GLCSumRight.lean) over the prescribed
   legs. The forward map projects to the actual apex map, and its path
   goes from the prescribed legs to the restrictions of that map.
   The inverse is constant at the chosen center. The [countable rational
   example](GLCSumTest.lean) takes the degree-zero line in every summand
   and a target line in degree −1. An endpoint-fiber vertex has a loop
   carrying the same nonzero normalized class on every summand.

   **Sequences on the countable spine.** For chain maps
   `f j : F j ⟶ F (j+1)`, [glue the consecutive edges](GLCTelSequence.lean)
   at their common vertices. The [signed telescope](GLCTelShift.lean)
   is the mapping cone of `id − advance` on the countable direct sum.
   On summand `j`, advance applies `f j` and includes the result in
   summand `j+1`. The [universal cocone](GLCTelInitial.lean) has this
   telescope as its tip. Its legs are the summand inclusions followed
   by the right cone inclusion. Each [mixed triangle](GLCTelLeg.lean)
   tracks leg `j` to `f j` followed by leg `j+1`. Its track subtracts
   the restriction of the cone path from the constant path at leg `j`.

   In every parameter dimension [read the cocone](GLCTelCocone.lean)
   as compatible simplices on consecutive edges. A [simplicial
   retraction](GLCTelRetract.lean) embeds this full cocone space in
   the full span undercategory for the difference map and the zero
   arrow. [Projection](GLCTelProject.lean) subtracts the two span
   tracks to cancel their common start. The [section](GLCTelSection.lean)
   assembles the signed differences on all summands. Their composite
   on the span side fixes the canonical cone. This transfers actual
   simplicial contractions of all outgoing right mapping spaces.

   The [spine inclusion](GLCTelNerve.lean) into the ordinal nerve
   picks out exactly the strings supported on an adjacent pair. The
   strict diagram of all composites restricts to this spine diagram.

   **Sequences on the full ordinal nerve.** The same telescope is a
   [colimit of the strict diagram of all composites](GLCOrdTransfer.lean).
   The chosen extension has the specified tip and restricts exactly
   to the spine cocone. Its [triangle at any comparable pair](GLCOrdIntervals.lean)
   has the composite chain map as front edge and the original legs at
   its two vertices. The [path of this triangle](GLCOrdTracks.lean)
   runs from the earlier leg to the composite with the later leg.
   Higher simplices are chosen by lifting. The adjacent tracks are
   unchanged.

   The spine inclusion has [left lifting against every map with
   all inner horn lifts](GLCOrdNative.lean). The [construction](GLCOrdSpine.lean)
   orders missing strings by interval length and then by the size of
   their support after adjoining the successor of the minimum.
   The [simplex on this enlarged support](GLCOrdAttach.lean) meets the
   old domain exactly in the horn missing that successor. One inner
   horn lift extends over the simplex and the missing face together.
   Unions of chains preserve the closure condition used in the proof.

   For any quasicategory, restriction of full cocone spaces along the
   spine lifts [all boundaries](GLCOrdCovers.lean), including the empty
   boundary. Given compatible boundary data, the [space of choices](GLCOrdChoices.lean)
   over the indexing simplicial set lifts inner horns by [joining the
   indexing horn to the parameter block](GLCOrdJoin.lean). Restriction
   therefore [lifts against every monomorphism](GLCOrdComparison.lean)
   and has a section with a simplicial homotopy over the base.
   It preserves and reflects the colimit criterion via contractions
   of the actual right mapping spaces.

   For multiplication by `j+2` on rational lines, the [full ordinal
   test](GLCOrdTest.lean) retains the normalized coefficient `−1`
   from the [signed spine calculation](GLCTelTest.lean). Every strict
   interval carries a nondegenerate path, including the two-step arrows
   outside the spine.

   **Arbitrary coherent sequences.** For any simplicial map from the
   nerve of the natural numbers to the field-complex nerve,
   [extract its objects and consecutive chain maps](GLCSeqEdges.lean).
   They recover the spine exactly. The [signed telescope](GLCSeqTracks.lean)
   of those maps gives a colimit of the original coherent diagram.
   [Lifting its spine cocone](GLCSeqLift.lean) preserves the apex, the
   summand legs and each consecutive track, including its minus sign.
   For every interval, the track runs from the earlier leg to the
   given diagram arrow followed by the later leg. The [space of
   extensions](GLCSeqChoices.lean) with that entire spine cocone fixed
   is simplicially contractible, and every vertex is universal.

   The [rational example](GLCSeqTest.lean) takes a zero arrow followed
   by the inclusion into its cone and repeats the last vertex. Two
   diagrams agree on every edge but differ on the first triangle.
   The one with normalized track coefficient 1 cannot arise as a
   strict sequence of composites. Its lifted cocone contains a
   [tetrahedron](GLCSeqTetra.lean) with exactly this triangle and the
   three interval triangles as faces.

   **Sequential compactness on normalized mapping homology.** Let D be
   any coherent sequence, T its signed telescope and A a field complex
   with bounded finite-dimensional cohomology. Write M(A,X) for the
   simplicial mapping module and Hₙ for normalized homology. For all
   n ≥ 0 there are [natural isomorphisms](GLCLimitCompare.lean)

       Hₙ(colimᵢ M(A,Dᵢ)) ≅ colimᵢ Hₙ(M(A,Dᵢ)) ≅ Hₙ(M(A,T)).

   Both colimits here are ordinary sequential colimits, using the
   actual consecutive chain maps. Forgetting the first to simplicial
   sets preserves this colimit. For every comparable pair, the
   [homology map](GLCLimitSequential.lean) agrees with the action
   of the actual coherent edge. The comparison uses the legs of the
   chosen universal cocone and commutes with precomposition in A.
   This applies in particular to [finite sums of one-term fields](GLCLimitNatural.lean)
   in arbitrary degrees.

   [Finite support and cone exactness](GLCLimitExact.lean) give both
   factorization and eventual equality. The partial geometric series
   recovers each finite set of summands after applying the difference
   map. Folding forward to a later stage kills differences on this
   support. Separately, [lifting cycles](GLCLimitCycles.lean) and
   [descending past boundaries](GLCLimitDescent.lean) prove that
   sequential colimits commute with homology.

   The [rational test](GLCLimitTest.lean) adds a line in degree −1 at
   every step. Each step contributes an H₁ class missed at the previous
   stage. Taking the telescope itself as source, [even the identity
   class](GLCLimitFailure.lean) in H₀ fails to factor through any stage.

   **A cofibrant model for sequential mapping spaces.** For the same
   D, let Fᵢ be its vertices and fᵢ the chain maps of the consecutive
   edges. The [replacement](GLCReedyStages.lean) at i is the sum of Fᵢ
   and one identity cone for each earlier Fⱼ. Keep the old cones and
   send x in Fᵢ to (inr x, fᵢ x) in the new cone and Fᵢ₊₁. After
   applying M(A,−), the transitions are [cofibrations](GLCReedyComparison.lean)
   of Kan complexes. The natural projection back to the given sequence
   [lifts against every simplicial monomorphism](GLCReedyLifts.lean)
   at each index and is a based simplicial homotopy equivalence there.

   Take the ordinary simplicial colimit R of this cofibrant replacement
   as the sequential homotopy colimit model. Two [actual comparison
   maps](GLCReedyMono.lean) give

       colimᵢ M(A,Fᵢ) ← R → M(A,T).

   Both maps are natural in A. The left one is a based simplicial
   homotopy equivalence for all A. The right one is such an equivalence
   for perfect A. On normalized homology the right map equals the left
   map followed by [the earlier comparison](GLCReedyCompare.lean).
   To obtain [actual homotopy inverses](GLCReedyEquiv.lean), choose a
   generalized inverse on normalized chains over the field. Contract
   the acyclic complements by boundary filling and [keep zero fixed](GLCReedyContract.lean)
   throughout the simplicial homotopies.

   The legs into R carry [interval homotopies](GLCReedyCocone.lean)
   between each leg and the next leg composed with the step. Projection
   makes them constant. Evaluation gives precisely postcomposition by
   the [signed adjacent triangle paths](GLCReedyTrack.lean) of the
   original full-ordinal cocone, in every input simplicial degree.
   The [rational tests](GLCReedyTest.lean) detect coefficient −1 and a
   surviving class in H₁. Another [based edge](GLCReedyDelay.lean) first
   bounds a null triangle at stage d+1 and also bounds one in R.

   **Mapping into the coherent nerve of Kan complexes.** For simplicial
   sets X and Y in universe u, use the pinned presheaf exponential Yˣ.
   With Y Kan, [restriction along any monomorphism](GLCSpacesInternal.lean)
   Z → X is a Kan fibration Yˣ → Yᶻ. In particular Yˣ is Kan. To prove
   the [horn extension](GLCSpacesProduct.lean), transport the relative
   cylinder lift through [simplex reversal](GLCSpacesReverse.lean)
   so either endpoint may be prescribed. On Δ[n] with missing vertex
   i, the two homotopies from min(i,x) to i and x preserve Λ[n,i].
   They preserve [the union](GLCSpacesBox.lean) of X × Λ[n,i] with
   Z × Δ[n] as well. Extend first backwards from the constant vertex
   and then forwards to the identity.

   Restrict the closed self-enrichment to Kan complexes. The resulting
   [coherent nerve](GLCSpacesNerve.lean) is a quasicategory in universe
   u+1. For any field complex A, [enriched postcomposition](GLCSpacesFunctor.lean)
   gives a simplicial map from the field-complex nerve to this nerve.
   It sends the entire telescope cocone to a [cocone of spaces](GLCSpacesSequence.lean)
   on the image of D. Its legs are postcomposition by the telescope
   legs. For each i ≤ j the uncurried path from the image triangle
   acts by composition with the original path. For j = i+1 this is
   exactly the [evaluated homotopy through R](GLCSpacesComparison.lean).
   [Evaluation at the identity](GLCSpacesTest.lean) reads coefficient
   −1 from a nondegenerate internal-Hom edge over the rational sequence.

   **Straightening compatible paths.** For a sequence of simplicial
   sets Xᵢ with steps uᵢ, take a Kan target Y. A simplex of the
   [family space](GLCStraightFamily.lean) consists of a path in
   each Y^(Xᵢ) with that simplex as parameter. Its starting point is
   the i-th leg. Its endpoint is the next leg restricted along uᵢ.
   This [space is Kan](GLCStraightKan.lean). When the steps are monic,
   a family over any simplicial parameter P can be [straightened
   relative to any subcomplex](GLCStraightRelative.lean) where the paths
   are already constant. Fill a square with stationary top and lift
   its remaining side along the restriction fibration. Repeating this
   for successive steps gives the simultaneous homotopy. A strict
   family descends uniquely to the ordinary union by the cartesian
   adjunction. Restriction from maps out of the union therefore
   exhibits a [strong deformation retract](GLCStraightRetract.lean).

   For the original sequence of mapping spaces, the chosen stage sections
   commute with steps via the signed slides. Their projections are
   constant. This gives [reflection of homotopies](GLCStraightReflect.lean)
   after pulling families back to the cofibrant sequence. The stage
   projections lift against the whole [boundary of a square](GLCStraightLift.lean),
   producing a homotopy from the pulled-back [comparison with slides](GLCStraightEvaluate.lean)
   to strict restriction. Composing with the equivalence from R to
   M(A,T) for perfect A gives the following [simplicial homotopy
   equivalence](GLCStraightCoherent.lean) for every Kan Y

       Y^M(A,T) → families(i ↦ M(A,Fᵢ), Y).

   The comparison uses precisely the adjacent triangle paths in the
   image of the full-ordinal cocone. Testing with the identity map and
   then the identity of the [rational line](GLCStraightTest.lean)
   detects coefficient −1 and a nondegenerate edge.

   **Sequential compactness in the Kan-space nerve.** For any coherent
   diagram D on the nerve of ℕ and any perfect field complex A,
   [`Spaces.Bridge.sequential`](GLCBridgeSequential.lean) proves
   `Cocones.IsColimitVertex (Spaces.diagram A D) (Spaces.cocone A D)`.
   This uses the chosen signed telescope cocone, including its coherent
   extension over the given D. The proof restricts to consecutive edges
   and transfers initiality back along `Ordinal.initial_iff`. The
   `restricted` theorem also gives the exact `Spaces.spine_iff` form.

   Here is how the full cocone category enters the argument.

   * [Each joined simplex](GLCBridgeTrain.lean) gives one panel for
     every consecutive arrow. The panels share a whole face.
     [Splitting off an interval](GLCBridgeIndex.lean) records whether
     an intermediate vertex is present in a flag. In a left mapping
     simplex from b to d, the two bits record the adjacent arrow's
     second vertex and the apex of b. The resulting
     [square](GLCBridgeDisplay.lean) starts at the track of d and
     ends at the track of b postcomposed with the apex map.
   * [`charts` and `chart_map`](GLCBridgeChart.lean) identify all
     left mapping simplices, compatibly with all parameter maps,
     with compatible flags in the endpoint-path pullback at d.
     [`track_film`](GLCBridgeIdentify.lean) identifies the cut
     with the signed comparison above. Its homotopy equivalence
     gives an [actual fiber contraction](GLCBridgeContract.lean).
     The earliest vertex present in a flag supplies the reversed
     [interval parameter](GLCBridgeTime.lean) for contracting the
     left mapping space.
   * The left contractions for all d give boundary lifts for the
     outgoing slice and hence contract the actual right mapping
     spaces. [`right_fiber`](GLCBridgeRight.lean) gives a simplicial
     homotopy equivalence between each right mapping space and the
     universe lift of its endpoint fiber. Its vertex bijection reads
     the actual apex map and squares in the joined edge. The extensions
     in higher degrees use lifting choices after contractibility has
     been proved. No naturality of these choices is asserted.
   * The [rational regression](GLCBridgeTest.lean) maps the non-strict
     triangle of `Coherent.Example.diagram` into spaces. Evaluating
     its track at the identity recovers coefficient 1, even though
     every edge agrees with the strict diagram.

   This proves preservation of the specified sequential colimits.
   Arbitrary filtered compactness and Ind-completion remain open.

   **Strict idempotents and signed telescopes.** For a field complex X
   and chain map p with p² = p, [the diagram](GLCIdemIndex.lean) sends
   the two distinct arrows 1 and e of the one-object category to the
   identity and p. Its [restriction](GLCIdemRestriction.lean) along
   ℕ sends every strict step to p. Equality with the ordinal diagram
   holds on all simplices. The colimit of this restriction has apex
   Cone(id − shift) and the prescribed signed triangles.

   * The [finite prefix operator](GLCIdemSum.lean) and the
     [image splitting](GLCIdemSplit.lean) give a [chain homotopy
     equivalence](GLCIdemHomotopy.lean) from the telescope to im(p).
     In [every degree](GLCIdemImage.lean), the cohomology of each
     stage inclusion becomes the canonical map onto im Hⁿ(p).
   * For the [projection](GLCIdemRational.lean) (x,y,z) ↦ (x,y,0),
     the head induces (x,y,z) ↦ (x,y) in H⁰. The [kernel and rank
     calculation](GLCIdemRank.lean) detects every nonzero class in
     the plane. The [first track](GLCIdemTest.lean) still has
     coefficient −1 on the complementary line.
   * The indexing functor is [final in the ordinary categorical
     sense](GLCIdemFinal.lean). For its [comma nerve](GLCIdemComma.lean),
     precomposition with collapse to a point is a simplicial homotopy
     equivalence on internal Homs into any Kan target.

   **Coherent transfer for the strict diagram.** For every cocone
   on the full diagram defined by p, [`Transfer.along_iff`](GLCTransferRestriction.lean)
   proves that it is a colimit exactly when its restriction along
   the ordinal is a colimit. Both criteria use contractions of all
   outgoing right mapping spaces in the respective cocone categories.

   * [Evaluate the forward comma homotopy](GLCTransferComma.lean)
     to get a common successor. [Appending its arrow](GLCTransferExtra.lean)
     commutes with faces and degeneracies. [Reassociating the join](GLCTransferJoin.lean)
     gives an [edge to every cocone](GLCTransferFaces.lean) whose
     apex edge is that cocone’s leg.
   * An initial full cocone exists by the small-colimit theorem.
     The edge just constructed and initiality [split the idempotent](GLCTransferUniversal.lean)
     in the homotopy category. The [signed telescope head](GLCTransferHead.lean)
     splits the same idempotent. Hence the apex comparison is invertible.
     Lifting through the cocone projection transports initiality,
     and restriction preserves the apex edge.
   * [`Transfer.image`](GLCTransferImage.lean) gives a colimit
     with apex im(p). Its leg is chain-homotopic to the image projection.
     From the signed telescope to the restriction there is an
     [actual equivalence of cocones](GLCTransferComparison.lean).
     A [relative horn lift](GLCTransferAdjust.lean) fixes the apex
     map to be exactly the chain projection. The [rational test](GLCTransferTest.lean)
     reads −1 from a face of the comparison tetrahedron and checks
     (x,y,z) ↦ (x,y) on H⁰ of the full leg.

   **Projection up to chain homotopy.** Given a homotopy f² ≃ f on
   a field complex X, [transport to the split cohomology model](GLCProjectorModel.lean)
   yields a strict chain projection with degree-i component Hⁱ(f).
   Write P for its image. The maps X → P → X compose to f up to
   a specified homotopy, and P → X → P is the identity strictly.
   [The same cohomological bounds](GLCProjectorPerfect.lean) work for
   the retract. [`Projector.ordinary`](GLCProjectorQuotient.lean)
   proves Mathlib's ordinary `IsIdempotentComplete` for the homotopy
   category of field complexes. The splitting of an idempotent on
   a perfect object stays perfect.

   * [The strict diagram](GLCProjectorCoherence.lean) uses the
     signed telescope comparison above. If a full coherent diagram
     D with generator f is supplied, [its mixed simplices](GLCProjectorSupplied.lean)
     give a colimit with the same apex P. Here the triangle of D
     supplies f² ≃ f.
   * Full simplicial embeddings induce [full embeddings on cocone
     categories](GLCProjectorReflect.lean) for any indexing shape.
     [`walking_colimit`](GLCProjectorDiagram.lean) checks the colimit
     criterion inside the perfect nerve for each supplied map from
     the entire walking-idempotent nerve. [`compare`](GLCProjectorParallel.lean)
     chooses both perfect colimits with a common apex and compares
     their legs up to chain homotopy after the model projection.
     This gives no natural transformation between the diagrams.
     A single homotopy f² ≃ f does not supply D in these statements.
   * The [rational endomorphism](GLCProjectorDisk.lean) acts by
     (x,y,z) ↦ (x,y,0) on the cube and by doubling on a nonzero
     contractible disk. Its square [reads 4 instead of 2](GLCProjectorDefect.lean)
     on the disk. The disk contraction gives the specified homotopy.
     The image [identifies with the plane](GLCProjectorPlane.lean)
     up to chain homotopy, with [coordinates (x,y)](GLCProjectorTest.lean)
     on H⁰.

   General coherent idempotent completeness, arbitrary filtered
   compactness and stable Ind-completion remain outside these results.

   **Finite subsets of an arbitrary small family.** For a family F of
   field complexes indexed by J in the field universe, write D(s) for
   the coproduct on a finite subset s of J and D(∞) for the whole
   coproduct. [Adjoining a formal top](GLCSupportTop.lean) gives
   [a join-defined cocone](GLCSupportCone.lean) on the nerve of the
   inclusion poset. [Its image](GLCSupportImage.lean) under mapping
   from A has actual Kan spaces M(s) = Map(A,D(s)) and apex M(∞).
   The edge at s is postcomposition by the coproduct inclusion.

   * If A has bounded finite-dimensional terms, [cochain support](GLCSupportTerms.lean)
     and [good truncation followed by inverse Dold–Kan](GLCSupportColimit.lean)
     give an ordinary simplicial-module colimit. For a parameter K with
     finitely many nondegenerate simplices in total, every K → M(∞)
     [factors through one M(s)](GLCSupportUniform.lean). Any prescribed
     restriction from an earlier stage survives on enlarging s. Equality
     descends to the union of the two supports for arbitrary K and A.
   * For arbitrary A the [literal union](GLCSupportUnion.lean) of the
     M(s) is their ordinary simplicial-set colimit. [Every horn](GLCSupportKan.lean)
     there fills at a finite stage. For A with bounded finite-dimensional
     cohomology the inclusion of that union in M(∞) is a
     [simplicial homotopy equivalence](GLCSupportPerfect.lean). One
     homotopy moves a finite parameter to a finite stage and preserves
     every stage on which it already lands. Strict support can fail for
     [an unbounded contractible representative](GLCSimplexStageTest.lean).
   * [Coordinate projections multiply by intersection](GLCSupportIntersection.lean).
     Hence the [latching map](GLCSupportLatching.lean) from the colimit
     on all proper subsets of b to M(b) is monic. For a Kan target Y,
     [relative horn lifting](GLCSupportParameter.lean) retains the
     prescribed maps on every proper subset simultaneously.
     For perfect A, [restriction to the union](GLCSupportExtension.lean)
     lifts parameter subcomplexes. Thus any strictly compatible family
     M(s) × P → Y [extends to M(∞) × P](GLCSupportStrict.lean) relative
     to prescribed data on a subcomplex of P.
   * For J = Set ℕ, [diagonalization](GLCSupportDiagonal.lean) misses
     a label j in any countable sequence of finite subsets. The rational
     line sees [a nondegenerate edge supported exactly at j](GLCSupportTest.lean),
     absent from every stage of that sequence.

   **Strict and coherent maps out of the Kan union.** For the same
   finite-subset poset, a path crossing from a stage string to an
   apex simplex [splits into two flags](GLCFlagSplit.lean). The first
   flag records intermediate stages and the second records apex
   vertices. [Prefix and suffix composition](GLCFlagGrid.lean) and
   reindexing give [inverse constructions](GLCFlagAssembly.lean) for
   actual join cocones. They give [simplicial isomorphisms](GLCFlagParameters.lean)
   on the entire cocone category and on its outgoing right mapping
   spaces, in all dimensions.

   * Call a cell strict when all its maps are independent of the first
     flag. This tests nonconstant flags too. For every simplex of
     apexes, such data [glue uniquely](GLCFlagLift.lean) to a coherent
     extension by the Kan union U. This identifies the
     [simplicial subset of strict cells](GLCFlagSubcomplex.lean) with
     the slice under U in the nerve of Kan spaces. It includes higher
     simplices and need not contain every cell between its vertices.
   * The identity of U gives an initial vertex in this subset. For
     perfect A, [the two inverse triangles](GLCFlagWitness.lean) for
     U → M(∞) let us [transport initiality](GLCFlagTransfer.lean)
     there. The resulting vertex is [exactly the original image
     cocone](GLCFlagMatch.lean) after identifying the base diagrams.
     [The rational edge test](GLCFlagTest.lean) evaluates its actual
     mixed cell and still detects a missing label for every countable
     sequence of stages.
   * For strict endpoints, the [injection of right mapping spaces](GLCFlagCriterion.lean)
     has image exactly the simplices whose **last** vertex track is
     independent of the first flag. The initial face already forces
     the earlier tracks.

   **Unrestricted flags and the finite-subset colimit in spaces.**
   For every family F of field complexes with labels in Type u and
   every source A, the canonical cocone on the Kan union U is
   [initial in the full cocone category](GLCUnionFlagInitial.lean).
   For perfect A, `Resolution.perfect` applies `full_of_flags` to
   the actual image under Map(A,−) of the augmented diagram of finite
   sums. Its apex is Map(A,∐ F).

   * A simplex of [the resolution](GLCUnionFlagToken.lean) records
     a stage string, a starting vertex, a flag and a point supported
     there. Reindexing and prefix composition give the quotient
     relations. [Maps out of it](GLCUnionFlagTracks.lean) represent
     arbitrary parameterized tracks, including tracks that vary
     with the flag.
   * The projection to U forgets the flag. In its mapping cylinder,
     intersecting all stages with a finite set s and masking the
     point defines a retraction onto the piece supported on s.
     Appending s provides [two interval homotopies](GLCUnionFlagMove.lean).
     Their common endpoint gives a relative extension on each piece.
     Pieces intersect according to intersection of finite sets,
     so [induction on cardinality](GLCUnionFlagCover.lean) glues
     extensions without choosing a countable cofinal family.
     [Restriction into a Kan target](GLCUnionFlagEquiv.lean) is
     therefore a simplicial homotopy equivalence.
   * [Charts for outgoing left mapping simplices](GLCUnionFlagChart.lean)
     take values in the endpoint fiber over the target track.
     The [canonical postcomposition map](GLCUnionFlagCanonical.lean)
     is precisely restriction along the projection. Contracting
     the resulting charts and applying the left-to-right initiality
     criterion proves `Resolution.unrestricted` for every target.
   * [The rational regression](GLCUnionFlagTest.lean) fixes the input
     and varies only the flag along ∅ ⊆ {j}. It distinguishes a
     degenerate edge from the nondegenerate edge at j, and checks
     contractibility for this non-strict target. For labels in Set ℕ,
     j can avoid every stage of any specified countable sequence.

   **Finite-subset colimit in the field-complex nerve.**
   Let F be any family of field complexes indexed by J in Type u.
   For the full nerve of Finset J, [`Direct.colimit`](GLCDirectInitial.lean)
   proves initiality of the original augmented cocone of finite sums.
   Its apex is ∐ F. Each stage uses the specified inclusion, and
   composing with the j-th summand gives the same edge as in the
   discrete coproduct. The paired theorem `Direct.preserved` applies
   the preceding Kan-space result to mapping out of a perfect source.

   * The [mixed flag description](GLCDirectGrid.lean) works for a
     strict diagram in a simplicially enriched category. For complexes,
     an [outgoing left mapping simplex](GLCDirectDisplay.lean) contains
     an apex map and tracks interpolating between the prescribed target
     and postcomposition of the original cocone.
   * To read coordinate j on any string, [adjoin j](GLCDirectCoordinate.lean)
     to every stage and restrict to its summand. Assemble these maps
     using the enriched coproduct. When j was already present at the
     starting vertex i, [reindexing by max(i,−)](GLCDirectClamp.lean)
     shows that the modification leaves that coordinate unchanged.
     Thus [decoding recovers every original track](GLCDirectRetract.lean).
   * The parameter space for this construction is the flag resolution
     at source zero, with terminal base. The constant-map comparison
     into a Kan target is a simplicial homotopy equivalence. Its
     [endpoint fiber](GLCDirectFiber.lean) over the given target
     track contracts. The [natural retraction](GLCDirectBack.lean)
     transfers this contraction to outgoing left mapping spaces,
     so the right mapping spaces contract for every target cocone.
   * For J = Set ℕ, [the rational test](GLCDirectTest.lean) gives an
     exact factorization test for the j-th injection through a finite
     stage. Every countable sequence misses a singleton leg. Projection
     to that summand kills all proposed stages and splits the injection.

   These statements concern the specified diagrams of finite sums.
   Arbitrary filtered compactness and stable Ind-completion remain open.

   **Nonmonic finite-subset diagrams.** Fix a family F as above and
   a complex B with a specified contraction of its identity to zero.
   At s take the finite sum of F over s, plus B. Every proper
   inclusion kills B and acts by inclusion on the finite sum.
   The [natural projection](GLCDiscardSetup.lean) is an objectwise
   chain homotopy equivalence. When B is nonzero, every proper
   transition fails to be monic.

   [`Discard.preserved`](GLCDiscardPreserve.lean) proves initiality of
   the cocone with apex ∐ F and of its image under mapping out of any
   perfect source. Its [actual nerve legs](GLCDiscardLeg.lean) are
   projection followed by the finite-sum inclusion.
   The [contraction on mapping simplices](GLCDiscardDisk.lean)
   commutes with the indexing arrows. A [flag formula](GLCDiscardAction.lean)
   turns it into a deformation of the full cocone category over the
   unchanged apex. To extend a boundary based at the proposed initial
   vertex, first use initiality for the original diagram. Then
   [lift a relative cylinder](GLCDiscardRepair.lean) along the apex
   projection to recover the prescribed boundary. The [image comparison](GLCDiscardImage.lean)
   respects the action on all mixed simplices.

   In the [rational test](GLCDiscardTest.lean), J = Set ℕ and B is
   the cone of the identity on the line in degree −1. A transient
   cycle q has coordinate 1 in degree −1 and is nullhomotopic.
   The first proper transition kills q. The projection has no
   strict left inverse. A permanent class p still reads 1 on
   cohomology in degree −1. For every countable sequence of stages
   there is a nondegenerate mapping edge seen at one singleton and
   missed by every stage of the sequence. The construction requires
   the indicated natural deformation and leaves arbitrary filtered
   compactness and stable Ind-completion open.

   **Finite subcomplexes of the original field complex.**
   For an arbitrary complex X, [Stage X](GLCSubstageOrder.lean)
   is the small directed poset of graded subspaces stable under d,
   finite-dimensional in each degree and zero outside a finite set.
   Joins are degreewise sums. The [least subcomplex](GLCSubstageGenerate.lean)
   containing a finite list of homogeneous generators is spanned by
   those generators and their differentials. Every stage has such a
   [finite presentation](GLCSubstageExhaust.lean). No homogeneous
   basis or splitting of X enters the indexing diagram.

   * The [actual inclusions](GLCSubstageDiagram.lean) form an
     [ordinary colimit cocone](GLCSubstageUnion.lean) with apex X.
     Each stage is perfect. Maps from bounded complexes with
     finite-dimensional terms factor strictly. Equality after inclusion
     is equality at the join, even without a bound on the source.
   * For those bounded finite-dimensional sources, a single stage
     contains the images of every component of a given cochain.
     [Lifting through good truncation](GLCSubstageChains.lean) uses
     injectivity one degree above the boundary to check the cycle
     equation. This yields ordinary colimits of the mapping chains,
     [simplicial mapping modules, normalized complexes and underlying
     simplicial sets](GLCSubstageMapping.lean), with factorization
     and eventual equality in every simplicial dimension.
   * The [join cocone](GLCSubstageAugment.lean) has those same legs.
     A [comparison edge](GLCSubstageBridge.lean) from an independently
     existing coherent colimit induces a surjection on cohomology.
     If a class at a stage dies in X, [adjoining one primitive](GLCSubstageRelation.lean)
     already kills it. Combined with the [actual mixed triangles](GLCSubstageTriangles.lean),
     this proves [an exact criterion](GLCSubstageCoverage.lean).
     The specified cocone is initial if and only if every cohomology
     class of the independent coherent apex comes from one of its
     finite-stage legs.
   * [Coordinate blocks](GLCEnvelopeSplit.lean) in degree i consist
     of cohomology, a complement Uᵢ to the cycles and a copy of Uᵢ₋₁
     mapped in by d. Choosing bases gives [one-term lines and two-term
     disks](GLCEnvelopeProject.lean). The basis choices enter only the
     proof. Their finite sums are [naturally isomorphic](GLCEnvelopeIso.lean)
     to coordinate subcomplexes. Each stage has a [least coordinate
     enlargement](GLCEnvelopeLeast.lean) determined by the projections
     that are nonzero on it.
   * A reflective inclusion of posets gives a [relative deformation
     of reversed nerves](GLCEnvelopePoset.lean). Index horns missing a
     non-first face become inner horns after adjoining the parameter
     block, including [index dimension one](GLCEnvelopeWall.lean).
     [Relative cylinder lifting](GLCEnvelopeCylinder.lean) then shows
     restriction of full join cocone categories [lifts every simplicial
     boundary](GLCEnvelopeCovers.lean) and detects initiality.
   * For these coordinate stages the [finite-sum colimit](GLCEnvelopeTransport.lean)
     gives the required [coverage and initiality](GLCEnvelopeClasses.lean).
     Mapping from any perfect complex [preserves this coherent
     colimit](GLCEnvelopePerfect.lean) in the Kan-space nerve.
   * In the [rational disk](GLCSubstageTest.lean), q in degree −1 is
     nonzero and has no primitive in the stage it generates. The
     generator h in degree −2 forces q = d h into its own stage.
     The [least coordinate enlargement](GLCEnvelopeTest.lean) of
     the first stage already contains a primitive, so this enlargement
     is strict.

   These results concern the full poset of finite subcomplexes of X.
   Arbitrary filtered compactness and stable Ind-completion remain open.

   **Strict diagrams over small filtered categories.** For a functor D
   to field complexes, let L be its ordinary colimit. No transition
   needs to be injective. Parallel arrows are allowed.

   * [Cycles](GLCFilteredCycles.lean) and [boundaries](GLCFilteredBoundary.lean)
     have stage representatives. Two representatives become equal at
     a common stage if they agree in L. A cycle bounding in L already
     bounds after one transition. The original legs give the
     [colimit of cohomology](GLCFilteredClasses.lean) in every degree.
   * For a perfect A, the [normalized mapping homology comparison](GLCFilteredMapping.lean)
     identifies the ordinary colimit of Hₙ Map(A,Dᵢ) with Hₙ Map(A,L),
     naturally in A. The proof represents all the shifted basis values
     at one stage and [equalizes the whole tuple](GLCFilteredTuple.lean)
     using the same pair of arrows. The [canonical comparison](GLCFilteredNormalized.lean)
     from the ordinary simplicial-module colimit to Map(A,L) becomes
     a quasi-isomorphism on normalization.
   * For **every small filtered ordinary category**, the [strict cocone](GLCFilteredCanonical.lean)
     is [initial in the full coherent cocone category](GLCWindowColimit.lean).
     The earlier [countable proof](GLCFilteredCountable.lean) used a
     telescope. The unrestricted proof uses all windows of finitely
     many objects and arrows, including the composites in each flag.
     A window can contain nondegenerate simplices of unbounded dimension.
   * On each window, [a common cone in the index](GLCFilteredWindow.lean)
     supplies comparison edges. A [zeroth horn](GLCWindowLeg.lean)
     compares two target cocones over an identity whenever their legs
     agree up to homotopy. These window edges need not agree on overlaps.
     To assemble them for a zero-differential target, choose a
     [linear retraction](GLCWindowSample.lean) of constants modulo
     eventually zero families, separately in each target degree.
     [Mapping into powers](GLCWindowProduct.lean) makes the resulting
     operation [commute with precomposition](GLCWindowAverage.lean).
     Each composable strict triple starts inside the fixed face, so
     [enriched composition](GLCWindowSimplex.lean) survives. Each
     [reindexing identity](GLCWindowPull.lean) holds above a finite bound.
     This gives [one global edge with the prescribed endpoints](GLCWindowGlue.lean).
   * [Detection by legs](GLCWindowDetect.lean) on the split cohomology
     model gives the missing inverse law for the [comparison](GLCFilteredCoverage.lean)
     on cohomology. Each class is carried by an actual edge from
     an initial cocone of a restricted diagram, and the window can
     retain [any prescribed finite family of flags](GLCWindowTest.lean).
   * In the [rational parallel-arrow test](GLCFilteredTest.lean) the
     identity and a rank-two projection act differently on the third
     coordinate. Postcomposition by the projection equalizes the arrows.
     The third coordinate dies in the colimit and the first survives
     in a window containing both arrows and their equalization triangle.
     In the [track test](GLCWindowTracks.lean) a rational triangle changes
     coefficient from +1 to −1 when the idempotent arrow is included.
     The assembled triangle retains −1 although all three faces agree.

   **Mapping into a filtered colimit.** For a perfect field complex
   A and the same small strict filtered diagram D, let U denote the
   ordinary simplicial colimit of the Kan spaces Map(A,Dⱼ).

   * The comparison U → Map(A,colim D) is a based simplicial homotopy
     equivalence. It is the tip of an [actual edge of cocones](GLCSpaceBridgeEdge.lean).
     [Identification on every mixed simplex](GLCSpaceBridgeImage.lean)
     and [transport in both directions](GLCSpaceBridgeTransport.lean)
     give an [if and only if criterion](GLCSpaceBridgeCriterion.lean)
     for the image of the canonical cocone to be initial.
   * [Simultaneously compressing two degeneracy operators](GLCSpaceBridgeCompress.lean)
     bounds the dimensions needed to impose all the relations of a finite
     simplicial parameter. A [relative lift in U](GLCSpaceBridgeFinite.lean)
     descends to a single stage after a transition, even for nonmonic
     diagrams. This applies to [entire homotopy squares](GLCSpaceBridgeCylinder.lean).
     For every K with finitely many nondegenerate simplices, maps from K
     to Map(A,colim D) [factor up to simplicial homotopy](GLCSpaceBridgeParameters.lean).
     Two stage maps become homotopic there exactly when they do so at
     a common stage.
   * The [same stage can cap a prescribed window](GLCSpaceBridgeWindow.lean)
     and carry a finite test. Restriction of the full cocone category
     [lifts into the slice](GLCSpaceBridgeLift.lean) at the resulting
     window cocone, including arbitrary coherent target cocones.
     On outgoing right simplices the [prism](GLCSpaceBridgePrism.lean)
     fixes the target and moves the source along the stage comparison
     edge. At one end only the target leg remains.
   * In the [shifted rational regression](GLCSpaceBridgeTest.lean) two
     parallel arrows give loops separated by the [based homotopy square
     invariant](GLCSpaceBridgeLoop.lean). A further transition makes the
     loops identical. The common image admits no based homotopy to zero
     in Map(A,colim D).

   **Coherent diagrams on countable filtered nerves.** For any small
   filtered ordinary category J with countably many arrows and **any**
   simplicial map g from its lifted nerve to the field-complex nerve,
   [Capped.filtered](GLCCappedFiltered.lean) proves that mapping from a
   perfect A preserves each colimit cocone of g. No strict functor
   representing g is required. The conclusion is initiality in the
   full join-defined cocone category of the Kan-space nerve. For strict
   diagrams, [ordinary_kan](GLCCappedTest.lean) discharges the earlier
   based comparison's remaining initiality condition under this countability
   hypothesis.

   * On a shape with an internal cone on its identity, an initial cocone
     gives a [splitting triangle](GLCCappedAbsolute.lean) in the full
     cocone category. The [fixed-source contraction](GLCFixedContract.lean)
     survives postcomposition using this triangle. In particular every
     existing colimit of this shape is absolute.
   * For a countable increasing exhaustion by internally capped pieces,
     [postcomposition on mixed tiles](GLCCappedTower.lean) commutes with
     both projection to the union and projection to the ordinal spine.
     [Capped.compact](GLCCappedPreserve.lean) uses the coherent sequential
     theorem on the diagram of apexes. The labels of nondegenerate cells
     in each piece and each degree must be small in the field universe.
   * In the absence of a weak terminal object, enlarge a [finite window](GLCCappedWindow.lean)
     by a fresh tip, its identity, and legs commuting with all prescribed
     arrows. The new window has its own cone. Enumerating arrows gives
     an [exhaustion](GLCCappedCountable.lean) covering every flag, including
     all its composite arrows.
   * To handle arbitrary countable filtered J, first use J × ℕ and
     [restrict to time zero](GLCCappedProduct.lean). A [cylinder lift](GLCCappedCylinder.lean)
     supplies a comparison edge over the identity of the apex. The smaller
     outgoing right mapping spaces are simplicial retracts of the larger
     ones. This argument works before and after applying Map(A,−).
   * The [rational grid regression](GLCCappedTest.lean) has two triangles
     with identical mapped boundaries. Evaluating their tracks at the
     identity recovers coefficients 1 and −1. The parallel-arrow test
     retains the nonzero based loop while proving the ordinary Kan
     cocone initial.

   **Arbitrary small filtered ordinary indices, coherent diagrams.**
   Countability enters [Capped.exhaust](GLCCappedCountable.lean) through
   its enumeration of all arrows. An exhaustion by internally capped
   subcomplexes of a nerve already supplies a countable weakly cofinal
   family of objects by taking their tips. The following results use the
   directed set of all finite windows instead. Let g be any simplicial map
   from the lifted nerve of a small filtered ordinary category J into the
   field-complex nerve. No strict lift of g or bound on the number of
   arrows is required.

   * [Wide.field_iff](GLCWideCriterion.lean) characterizes initiality of
     a given full coherent **field-complex** cocone. It is equivalent to
     its actual legs inducing ordinary colimit cocones on cohomology
     in every integer degree. The arrows of the latter diagrams read the
     actual [edges and triangles](GLCWideLeg.lean) of g.
   * The proof [detects](GLCWideDetect.lean) maps into a split target on
     the legs and [realizes](GLCWideRealize.lean) compatible classes by
     coherent cocones. [Averaging](GLCWideGlue.lean) triangles with fixed
     first and long edges preserves a specified homotopy class. This
     permits independent choices of cones on windows. Applying the
     construction to linear maps out of a single degree proves the
     [module universal property](GLCWideClasses.lean). For the converse,
     the comparison from an initial cocone is a quasi-isomorphism.
   * For perfect A, [Wide.mapping_colimit](GLCWideMapping.lean) proves
     the ordinary colimit comparison for normalized homology of the
     actual mapping modules in every nonnegative degree. It includes
     finite-stage representatives and eventual equality. The comparison
     is natural in the source. [Wide.lift_loop and Wide.meet_loop](GLCWideBased.lean)
     use genuine simplicial squares with both vertical sides zero.
     [Wide.same_loop](GLCWideCriterion.lean) witnesses eventual equality
     along one arrow for two loops at the same stage. The existence of
     a square descends, with no promise of descending a specified square.
   * [Rational regressions](GLCWideTest.lean) show that every countable
     sequence of finite subsums of a sum of copies of the rational
     three-space indexed by sets of naturals misses a based loop up to
     based homotopy. A second example pulls back the signed grid along
     projection from its product with this index. Both tracks survive
     mapping from the rational line and have identical boundary.

   **Relative extension on windows.** For a window W of finitely many
   object and arrow labels, choose any field-complex colimit q of the
   restriction. Let b be a field cocone on the full diagram, or just
   on a sufficiently large window U containing W. Take any comparison
   edge q → b|W in the join cocone category. Apply mapping from A to
   these data, and let y be an arbitrary coherent target cocone in spaces
   over the same domain as b.

   * [Probe.through](GLCProbeEnlarge.lean) and
     [Probe.window_test](GLCProbeWindow.lean) test the comparison
     on families of outgoing right maps from the mapped b to y.
     Restrict a family on a parameter subcomplex D ⊆ P to W and
     precompose with the mapped comparison. Such transports exist.
     For every choice the resulting family from the mapped q to y|W
     extends to P with its values on D fixed. This includes boundaries
     of all dimensions. The [transport](GLCProbeTransport.lean) uses
     the actual slice in the reversed cocone category. The
     [relative argument](GLCProbeRelative.lean) compares choices by
     lifting a square before returning to the
     [right mapping space](GLCProbeBoundary.lean).
   * The enlargement adds a tip, its identity, and finitely many legs.
     It works even if the tip was already among the labels. W can have
     flags of unbounded dimension. Neither W nor U needs to be filtered.
   * For b initial and A perfect, [Probe.eventual](GLCProbeSupport.lean)
     ensures every sufficiently large window comparison carries a given
     finite list of based loops up to based squares. [Probe.equalize](GLCProbeEquality.lean)
     realizes eventual equality of stage loops inside every cocone on
     sufficiently large windows. [Two rational tests](GLCProbeTest.lean)
     retain an omitted nonzero class and two distinct coherent triangles
     with equal boundary on indices without countable cofinal sequences.

   **Returning to the original source.** Work with a parameter inclusion
   A ⊆ P and any coherent target cocone in Kan spaces. Fix one extension
   of the apex family to P. A [chart](GLCOverlapChart.lean) extends the
   prescribed A-family to P on part U of the diagram, keeping this apex
   and the original source. [Compatible charts](GLCOverlapCombine.lean)
   glue over arbitrary unions by agreement on all shared mixed simplices.

   For a new window W take a comparison e from its mapped field colimit
   to the original source restricted to W. [Overlap.available](GLCOverlapWindow.lean)
   provides a filler N at the moved source and a cylinder on A over e.
   [Chart.neighbor_iff](GLCOverlapIntersection.lean) characterizes when a
   chart on W can agree with U. There must be a choice of N and boundary
   cylinder whose restriction to the intersection extends over P to a
   cylinder ending at the old family there. Even an empty intersection
   retains the common apex. [Overlap.restore](GLCOverlapReturn.lean)
   lifts this cylinder to W relative to A. The [rational test](GLCOverlapTest.lean)
   recovers a nondegenerate face with coefficient −1 on the boundary of
   Δ[2] and rules out a match when its projection is made degenerate.

   [Overlap.initial_of_descent](GLCOverlapInitial.lean) proves initiality
   conditional on [Descent](GLCOverlapDescent.lean) for every target and
   parameter problem. This requires a single compatible apex extension
   and a match for some enlarging window at every proper partial chart,
   including limit stages. Establishing this sufficient condition for
   unrestricted filtered ordinary indices remains open. There is no
   general filtered quasicategory or stable Ind conclusion here.

   **Matching on a capped window.** Let W have an internal cone on its
   identity and suppose U ∩ W contains the cone vertex and is closed
   under appending the cone leg. [Matching.enlarge](GLCMatchingGrow.lean)
   extends any chart on U to U ∪ W at the original source, relative
   to its entire parameter boundary. The [restriction](GLCMatchingRestriction.lean)
   of full cocone categories lifts every simplicial boundary. The proof
   [moves the old section](GLCMatchingRelative.lean) during the indexing
   contraction and returns it unchanged.

   For a nonempty family of such pieces inside W, prescribe maps in
   the right spaces on the pieces that agree on all shared mixed cells.
   [Data.same](GLCMatchingFamily.lean) reads the common apex off the
   shared vertex. [Matching.simultaneous](GLCMatchingSimultaneous.lean)
   fills W, including simplices outside their union. For a small filtered
   category with no weak terminal object, [finite_windows](GLCMatchingMapped.lean)
   places any nonempty finite list of windows in a single such W and
   supplies the field colimit comparison and its overlap match for these
   prescriptions. The data must cover the enlarged pieces containing
   the cap legs. [Matching.one](GLCMatchingWindows.lean) reduces existence
   over W to existence over its tip-only piece, including any retained
   endomorphisms there. [The rational test](GLCMatchingTest.lean) keeps
   two different triangles with the same boundary outside both pieces.

   **Extending old prescriptions to cone legs.** Old charts can omit
   the common vertex and all the new legs. For a nonempty family with
   common apex maps and agreement on overlaps, [Legs.family](GLCLegsFamily.lean)
   assembles the old union and gives a necessary and sufficient test for
   extending it over the capped window W, relative to the parameter
   boundary A. Choose a family on the tip piece extending that boundary.
   [Legs.tip_covers](GLCLegsWindow.lean) gives a reference extension over
   W using only this choice and the boundary. Its restriction to the old
   union must be homotopic to the old prescription relative to A.
   [Legs.relative_iff](GLCLegsCriterion.lean) proves independence of the
   reference and straightens such a homotopy to exact agreement.
   The test can fail already for one arrow. [The rational projection](GLCLegsTest.lean)
   of rank two on ℚ³ in degree
   zero fixes the old leg under postcomposition. The terminal leg is the
   identity. Extending would force the projection to act by the identity
   on cohomology. Both the field and mapped cocones here are colimits and
   the parameter boundary extends globally. This obstruction concerns
   the extra old prescription.

   **Choosing viable charts.** [Room](GLCViableUnion.lean) keeps the
   actual chart, its apex map and its parameter boundary fixed. Every
   finite list of indexing simplices must admit an enlargement keeping
   that chart. [room_iff](GLCViableBatch.lean) verifies this finite
   interpretation, including degenerate simplices and identified faces.
   A directed union of viable charts is viable. For a successor step,
   [Few](GLCViableChoice.lean) requires a finite list of representatives
   on the enlarged domain up to homotopy relative to the boundary,
   after one finite test. The representatives need no future extensions.
   A [relative cylinder lift](GLCViableAdjust.lean) restores their
   exact values. At least one representative stays viable. If restriction
   to the old domain has boundary lifting, [preserve](GLCViableCap.lean)
   keeps every chosen extension over a finite new domain viable.
   [The signed test](GLCViableTest.lean) retains distinct rational
   triangle values with identical faces over one constant apex. The
   rank-two projection above fails the new condition. For arbitrary
   coherent Kan targets, [Viable.initial](GLCViableMapped.lean) still
   requires a viable seed and the finite representative condition for
   one missing simplex at each proper viable enlargement of the seed.

   **A linear lift of the coherent representable.** For simplicial
   k-modules X and Y, [internal](GLCLinearPostParameters.lean) is the
   simplicial module of linear families. At parameter t it records a
   linear map X(s) → Y(s) for each simplicial restriction t → s, with
   the naturality square for every further restriction. Pointwise
   composition makes the category of simplicial modules a [locally
   Kan simplicial category](GLCLinearPostCategory.lean). The ordinary
   arrows are exactly the natural transformations of modules.
   [Realization](GLCLinearPostForget.lean) embeds these Hom objects
   into the cartesian mapping objects used in Spaces.

   For a fixed field complex A, [action](GLCLinearPostAction.lean)
   sends a simplex g of Map(B,D) to linear postcomposition on Map(A,B)
   with values in Map(A,D). This is a morphism of simplicial modules.
   [LinearPost.represent](GLCLinearPostFunctor.lean) respects enriched
   composition and identities. On ordinary arrows it gives FiberCone.push.
   [lift_forget](GLCLinearPostCocone.lean) recovers the original
   Kan-space map on the full join-defined cocone simplicial set after
   forgetting the linear structure. The [rational regression](GLCLinearPostTest.lean)
   separates two lifted cocones with the same apex and boundary by
   their linear tracks of coefficients +1 and −1. The lift retains the
   coherence of the given diagram. General rectification and unrestricted
   filtered preservation remain open.

   **Strict replacement for a cocone over one arrow.** For any coherent
   triangle in the nerve of simplicial k-modules, write f and g for
   its short arrows and p for its track from the long arrow to g ∘ f.
   Replace the middle object Y by [pairs](GLCPathRectBundle.lean) of y
   in Y and a path ending at g(y). The [first arrow](GLCPathRectLift.lean)
   records both f and p. Evaluation at the initial endpoint is the
   second arrow. These give an ordinary strict [2]-diagram recovering
   the long arrow exactly, with [natural change of apex](GLCPathRectApex.lean).
   Projection onto Y admits a section and a [relative deformation](GLCPathRectRetract.lean).
   A [tetrahedron](GLCPathRectTetra.lean) supplies a [simplicial map
   on the whole triangular prism](GLCPathRectCompare.lean) from the
   strict replacement to the given coherent triangle, constant on the
   long side. The moving component is invertible in the nerve's
   homotopy category. [lifted](GLCPathRectCone.lean) gives the precise
   comparison after forgetting a lifted field-complex cocone to Kan
   spaces. The [signed test](GLCPathRectTest.lean) changes the first
   strict arrow while keeping its projection, composite and apex fixed.
   The comparison changes the base diagram. It does not construct a
   homotopy in a fiber over a fixed base or treat arbitrary shapes.

   **Strict replacement for two composable arrows and a cone point.**
   A cocone over Δ[2] determines a coherent tetrahedron T. Number the
   cone point 3. First replace the triangle 013. [Inner horn
   extensions](GLCDoubleRectAttach.lean) retain T as an actual face
   while inserting the first comparison. The second replacement uses
   the 123 face of the resulting intermediate tetrahedron. Its long
   edge is exactly the shared edge of the two strict triangles. This
   [assembly](GLCDoubleRectAssemble.lean) supplies a strict functor on
   [3] and two 4-simplices meeting in that intermediate tetrahedron.
   Their [comparison](GLCDoubleRectCompare.lean) is defined on all of
   Δ[3] × Δ[1]. It fixes the entire 03 edge and both moving components
   are equivalences in the nerve homotopy category. [The cocone
   construction](GLCDoubleRectCone.lean) identifies the apex and checks
   the endpoints after forgetting a lifted cocone to Kan spaces.
   In the [rational test](GLCDoubleRectTest.lean), two minus signs
   cancel on the 123 face. The two nondegenerate inputs use the same
   base, with opposite nonzero 013 tracks. Every choice of fillers
   distinguishes them already on the first strict arrow. Choices
   need not be functorial. General filtered shapes remain open.

   **All finite paths with a cone point.** For every coherent
   (n+1)-simplex T of simplicial field modules, [rectify](GLCChainRectRun.lean)
   gives a strict functor D on [n+1] and a run from its strict simplex
   to T. This is an ordered string of n actual prism comparisons.
   In each [prism](GLCChainRectSweep.lean) the single moving column is
   a [path-bundle projection](GLCChainRectMotion.lean) invertible in
   the nerve homotopy category. Every face avoiding that vertex is
   [stationary throughout](GLCChainRectStationary.lean), including the
   already straightened prefix, the tip and the whole long edge.
   The [insertion step](GLCChainRectStep.lean) first fills the strict
   prefix in the ordinary nerve, then glues it to the original diagram
   and the prescribed comparison tetrahedron in the coherent nerve.
   Both use [relative inner horn filling](GLCChainRectFill.lean)
   on finite vertex sets. [The cocone theorem](GLCChainRectCone.lean)
   applies to the linear lift over Δ[n], with unchanged apex and the
   original Kan image at the final endpoint. [Signed inputs](GLCChainRectTest.lean)
   of every dimension at least three force different first strict
   arrows, even after all later steps. The higher tests repeat the apex
   of the nondegenerate tetrahedron. This proves existence object by
   object. Functorial choices, a single combined prism and extensions
   compatible across general filtered shapes remain separate questions.

   **Parallel arrows with one cone point.** For any join-defined
   cocone over the [lifted nerve](GLCPairRectShape.lean) of Mathlib's
   WalkingParallelPair in the coherent nerve of simplicial field
   modules, [rectify](GLCPairRectCofork.lean) constructs a strict
   replacement realized by an ordinary Cofork. The source leg and
   apex stay fixed. Both arrows lift to the same path bundle over
   the target, with [one comparison](GLCPairRectVertical.lean)
   on the whole diagram. The target column projects by a homotopy
   equivalence. Endpoint agreement follows from
   [naturality](GLCPairRectBoundary.lean) on the original cocone.
   The [gluing lemma](GLCPairRectGlue.lean) allows arbitrary
   simplicial parameters and checks all degeneracies. Each lifted
   arrow [recovers](GLCPairRectRecover.lean) its coherent triangle
   with the original target leg. In the [rational test](GLCPairRectTest.lean)
   the parallel maps are zero and identity. Changing only the
   right signed track changes only the right replacement arrow.
   This indexing category has no equalizing arrow. Attaching
   further arrows with relations would require compatible comparisons
   on the new higher cells. General filtered rectification remains open.

   **An equalizing arrow followed by an independent cone point.**
   Write K for the nerve of the walking parallel pair and N for
   the coherent nerve of simplicial field modules. An edge of the
   cocone category over K is the join diagram K ⋆ Δ[1]. Its two
   tetrahedra share the triangles 123 and 023. For every such edge
   [rectify](GLCEqualRectResult.lean) produces an ordinary Cofork,
   a separate map from its point to the original last vertex, and
   a [two-step comparison](GLCEqualRectCompare.lean) on the whole
   diagram. First insert C′ before the equalizing object C in
   A ⇉ B → C → D. A [linear correction](GLCEqualRectLift.lean)
   lifts the original equality track with both ends prescribed,
   giving the needed [outer face](GLCEqualRectOuter.lean).
   Next insert B′ before B, using one [common panel](GLCEqualRectStrict.lean)
   on both branches. The two moving [columns](GLCEqualRectColumns.lean)
   are homotopy equivalences. The [original equality track](GLCEqualRectRecover.lean)
   can be read from the replacement together with the projection.
   Over ℚ, opposite [signed tracks](GLCEqualRectTest.lean) force
   distinct strict arrows even in the control with equal original
   maps. The statement concerns this shape only. Further attachments
   require compatibility on their new faces.

   **Simultaneous parallel families.** Take K to be the lifted
   nerve of Mathlib's WalkingParallelFamily J for any J in Type,
   including Fin n and the empty type. For a coherent diagram
   K ⋆ Δ[1] in simplicial field modules, [rectify](GLCBranchRectResult.lean)
   gives one ordinary Cotrident and a separate final leg. All
   strict arrows compose with the cotrident projection to one map.
   Each label retains its own tetrahedron in the comparison.
   Faces 023 and 123 come from the common vertices and agree on
   edge 23, including when J is empty. These are exactly the
   [input conditions](GLCBranchRectInput.lean). The [gluing lemma](GLCBranchRectGlue.lean)
   works with arbitrary simplicial parameters. Restricting along
   [any pair of labels](GLCBranchRectRestrict.lean) uses the same
   panels, including for a repeated label. In the [rational example](GLCBranchRectTest.lean)
   the three tracks have coefficients 1, −1 and 2. The first
   and third original arrows coincide, yet all three replacement
   arrows are distinct. The indexing shape has no extra generators
   comparing pairs of labels. Further relations with prescribed
   higher cells and arbitrary filtered rectification remain open.

   **Filtered parallel charts.** Adjoin a terminal point to
   WalkingParallelFamily J using Mathlib's WithTerminal. The index
   [is filtered](GLCChartColimitFamily.lean) and retains distinct
   parallel arrows. For an arbitrary coherent diagram of field
   complexes on its nerve, map a given cocone out of A, lift it
   to simplicial modules, and apply simultaneous rectification.
   The cotrident and last leg define an [ordinary diagram and
   cocone](GLCChartColimitStrict.lean) on this same index.
   [resolve_field](GLCChartColimitTest.lean) identifies the mixed
   simplices of the replacement and proves an equivalence of
   initiality tests in the full Kan-space cocone categories.
   In particular [mapped_colimit](GLCChartColimitTransport.lean)
   proves initiality for the strict replacement of a colimit.
   No perfection assumption on A is needed for this terminal shape.

   The [terminal test](GLCChartColimitTerminal.lean) detects
   initiality by two inverse triangles on the leg at the top.
   Its normalization identities are [verified](GLCChartColimitIndex.lean)
   for ordinary terminal objects. The [slice comparison](GLCChartColimitSlice.lean)
   and [triangle cancellation](GLCChartColimitTriangle.lean)
   transport this test along the path bundle projection. The
   [field example](GLCChartColimitField.lean) detects zero and
   identity on the rational line. The [signed example](GLCChartColimitSigned.lean)
   yields a universal strict cocone with three distinct arrows.
   The family and field comparison here uses J and the field in
   Type. The argument relies on an actual terminal point. It
   supplies no compatibility between different charts in a
   general filtered diagram.

   **Parallel head and an infinite tail.** In GLCTailChartTest, take a
   type J of parallel arrows and a field F, both in universe zero.
   TailChart.Site J has the parallel family A ⇉ B, a common equalizing arrow
   B → C₀, and a ray C₀ → C₁ → ⋯. It is filtered
   and has no weak terminal object. Different labels remain distinct.
   The chart at n includes the same A and B with Cₙ as terminal vertex.

   For every coherent diagram into a quasicategory in SSet.{1}, restriction
   of full join cocones to the ray lifts against every monomorphism
   (relative). There is a section and a homotopy over the ray (retract).
   The induced maps of all right mapping spaces lift simplicial boundaries
   (outgoing). This uses an explicit reversed cylinder relative to the ray.
   Colimit initiality is equivalent to initiality after restriction (test).
   For field complexes, lifting the chosen signed telescope gives a
   colimit preserved by mapping out of every perfect source (of_extension).
   The comparison also holds for any other colimit cocone (preserves).

   For each mapped cocone, assemble builds a strict sequence of simplicial
   modules and an ordinary cocone with precisely the replaced chart legs.
   Its successor maps store the given triangle tracks. The correction
   offset carries the source path minus its constant endpoint path.
   It makes both strict legs agree under composition. The projections
   recover the tail arrows, and the constant sections recover their
   tracks (readback). Rational.separates distinguishes +1 and −1.
   The full cocone comparison uses restriction to the original ray.
   No equivalence of all higher coherences with the strict sequence,
   arbitrary filtered compactness, or Ind-completion is asserted.

   **The strict sequence and the coherent telescope.** Take a coherent
   diagram d on the entire nerve of the natural numbers in field complexes,
   and map its chosen signed telescope cocone out of a complex A. Both the
   field and its complexes are in universe zero. In GLCFoundations.Spaces.Ray,
   models and cone assemble an ordinary simplicial-module sequence and
   cocone over the same mapped telescope. For a TailChart extension of
   the chosen cocone, model_edges checks both assembly equations with any
   choice of local replacements. The resulting Kan diagram seq and
   join cocone full are defined on every simplex of the ordinal nerve.

   For every Kan test space, target_comparison gives a homotopy equivalence
   of the simplicial spaces of compatible families with adjacent paths.
   Under this equivalence the two maps from the apex mapping space are
   simplicially homotopic. The input maps are computed from the actual
   cocones by source_image and readings. Split.equivalent allows arbitrary
   transition maps and only requires nodewise sections with deformations
   over the projection. The proof lifts endpoint motions relative to the
   whole image of the family map. The squares in joinSquares glue across
   each successive seam. Signed.recover reads their boundary on a constant
   section, distinguishing +1 from −1 over the rationals and detecting a
   nondegenerate track for every nonzero coefficient.

   For A perfect, both_initial proves colimit initiality for both full
   ordinal cocones. The strict side uses the all-dimensional spine
   restriction theorem and the outgoing mapping-space criterion.
   This compares the two universal cocones through their test maps.
   It gives no equivalence of entire diagram categories and makes no
   claim of arbitrary filtered compactness or Ind-completion.

   **Countable filtered rays and comma nerves.** For J : Type u with
   Category.{v} J, IsFiltered J and CountableCategory J, Ladder.sequence
   is a functor from ℕ to J. The countability hypothesis covers both
   objects and each hom type. The construction enumerates all tagged
   arrows. At each step the next finite diagram includes the preceding
   cocone legs and its apex identity. Thus even for parallel morphisms,
   any two arrows from i into the ray agree throughout a common tail
   (eventually). Every StructuredArrow i (sequence J) is filtered
   (filtered), giving arbitrary finite diagram lifts (finite_lift).
   The dual initial and countable_limits supply the corresponding
   ordinary cofiltered results on the pinned Mathlib.

   For every comma vertex z, comma constructs two simplicial cylinders
   from the identity and the constant at z to a common map, fixing z.
   The common map takes each vertex to its first common height with z.
   Slice.comparison identifies the lifted comma nerve with pairs of a
   ray simplex and one higher simplex in the target starting at i.
   Slice.source and Slice.target check all simplicial operators using the
   operator that fixes the adjoined first vertex. Slice.criterion gives
   the contraction directly on these pairs. Slice.inclusion and
   Slice.evaluates implement restriction in universe u+1 for small J.

   Parallel.fork joins two distinct lifts of the same ordinal edge in
   the one-object category with composition max on ℕ. Each transition
   still separates some pair (Parallel.no_uniform). There is no global
   equalizing arrow.

   **Coherent finality of Ladder.** Import GLCStairsTest. For a small
   filtered ordinary category J in Type u with CountableCategory J,
   a quasicategory S in SSet.{u+1}, any d from the lifted nerve of J
   to S and any actual join cocone vertex x, Stairs.initial_iff says
   that x is initial exactly when its restriction along
   Ladder.Slice.inclusion J is initial. Stairs.realize also produces
   a universal cocone with the very same apex as any given universal
   ray cocone. It does not prescribe equality with that cocone on
   restriction.

   The proof uses the compatible finite windows defining this specific
   sequence. Stairs.factor_raise relates the common endpoint of the two
   comma prisms to the eventual chosen cap leg. On the product of J
   with ℕ, Stairs.tower exhausts every simplex by nested subcomplexes
   with a terminal cap, including all composites of the simplex.
   Stairs.on_parameters identifies the spine projection of the comparison
   with restriction on every parameter simplex. Stairs.time_fiber compares
   the maps with fixed endpoints on left mapping spaces. The proof of
   Stairs.time_initial also handles targets outside the pulled image
   by lifting an inverse triangle. The result uses contractibility of
   outgoing right mapping spaces in the full cocone category.

   Stairs.telescope and Stairs.test_on_ray recover the signed telescope
   apex and reduce preservation to one sequential test. Stairs.mapped
   applies it to a perfect source. Stairs.Example.signed checks distinct
   mixed 3-simplices over rational tracks with the same boundary, and
   Stairs.Example.parallel tests the max monoid above. The proof is
   specific to Ladder. Neither a general comma criterion for arbitrary
   functors nor unrestricted filtered compactness or stable Ind follows.

   **Countable filtered quasicategories.** Import GLCRungsTest. The
   theorem GLCFoundations.Rungs.final_ray takes a quasicategory K in
   SSet.{u+1} with Countable (Σ n, K.nonDegenerate n). For every
   L in that universe with finitely many nondegenerate cells in total,
   each diagram f from L to K must admit a vertex of the actual
   join-defined cocone object (including empty L). Rungs.join_iff
   identifies this hypothesis with Rungs.FiniteCones.

   One simplicial map a from the lifted nerve of ℕ to K then works
   for all targets X in SSet.{u+1} that are quasicategories and all
   diagrams d from K to X. A cocone is initial if and only if its
   restriction along a is initial. Every initial cocone on the ray
   yields one for d with the same apex, without prescribing equality
   of all its legs on restriction. Rungs.telescope gives the signed
   telescope apex for diagrams in the field-complex nerve, and
   Rungs.mapped proves preservation under mapping from a perfect source.

   Rungs.exhaust enumerates the simplices after adjoining natural number
   labels at vertices. The proof of countability uses nondegenerate
   generators and ordinal operators. Fresh labels let a new cone
   vertex stay distinct from the old window. Rungs.compute checks the
   extension on all mixed simplices. The proof lifts the entire spine
   by inner horns, applies the tower comparison and removes the labels
   by a cylinder over K. It does not require K to be an ordinary nerve.

   Rungs.Example.marks records a natural number on every map from [2].
   It admits cones and horn fillers. Two distinct nondegenerate
   triangles have the same boundary, ruling out an isomorphism with
   the nerve of any small category in Type 1. Example.tetrahedra
   checks that their cones in one common stage are distinct and
   coincide on the other three faces. No statement here removes
   countability or constructs a stable Ind-completion.

   **A single ray and its signed telescope.** Import `GLCRayConeTest`.
   For a quasicategory K in SSet.{u+1} assume countably many nondegenerate
   cells in total, and a cone on every diagram in K indexed by a simplicial
   set in the same universe with finitely many nondegenerate cells.
   For any field in Type u, `RayCone.simultaneous` chooses one resolution
   for every coherent diagram of field complexes on K and every perfect
   source. The cone `colimitCone` is initial in the full cocone category
   and remains so in the Kan-space nerve after mapping from that source.
   Its tip is the signed telescope apex of the restricted diagram.
   `RayCone.extensions` supplies simplicial homotopies in both directions
   over the tip projection. `Extension.tested` compares the mapped cocones
   with the same parameter, and `with_strict` also applies Ray's strict
   sequence comparison in universe zero. The test index cannot be an
   ordinary nerve. Its rational tracks with coefficients +1 and −1 give
   distinct mapped mixed tetrahedra with equal underlying triangle
   boundaries. This leaves uncountable filtered shapes and stable Ind open.

   **Countable neighborhoods in a filtered quasicategory.** Import
   `GLCNeighborhoodTest`. For any K in SSet.{u+1} assume inner horn
   filling and a cone for each simplicial diagram in K with finitely
   many nondegenerate cells in total, including the empty diagram.
   `Neighborhood.prescribed_core` puts any countable set of nondegenerate
   cells in a countable subcomplex with both properties. Each step
   adjoins inner horn fillers and cones on finitely generated hulls.
   `finite_image` factors any finite diagram through such a hull.
   `upper` gives a common neighborhood for every countable family.
   `union_eq` proves their supremum is the entire simplicial set.
   `together` factors countably many countable parameters through one
   neighborhood. `local_test` applies RayCone on each neighborhood.
   In the uncountable example every sequence of neighborhoods misses
   a nondegenerate triangle, while a single neighborhood carries the
   entire rational signed test. Passing from local tests to preservation
   for the full diagram remains open.

   **Coherent assembly over countable neighborhoods.** Import
   `GLCWindowGlueTest` with the hypotheses of Neighborhood above.
   `WindowGlue.comparison` identifies the full join cocone simplicial
   set of any diagram K → S in SSet.{u+1} with compatible local
   cocones on all countable filtered neighborhoods. `Family.overlap`
   checks equality on the full intersection, even when that intersection
   is not filtered. `limit` works over arbitrary simplicial parameters.
   `tower` recovers the earlier Union comparison on a parameter tower
   whose stages factor through windows. `mapping` and `map_limit` give
   the corresponding strict inverse limit for outgoing right mapping
   spaces with both endpoints restricted. `relative_iff` keeps a chosen
   apex family, boundary and old chart via Viable's directed union.
   `tested_iff` reduces preservation to contractions of compatible
   right mapping families against every target family. It still requires
   contractions of the limit, and the local colimits from RayCone can
   have different apexes. In the uncountable regression a normalized
   global cap supplies the compatible cones. Two incomparable countable
   windows share a signed rational diagram and distinguish its tracks
   in the mixed simplices. This argument uses the special cap and leaves
   arbitrary filtered preservation and stable Ind open.

   **Coherent transitions between neighborhood colimits.** Import
   `GLCApexNetTest`. For any diagram d from K to S in universe u+1,
   a choice of actual colimit vertices on the countable filtered
   neighborhoods gives [relative extension of comparisons](GLCApexNetPlan.lean)
   over any simplicial parameter mapping to the nerve of the neighborhood
   order. On each flag the comparison is a cone simplex over the first
   neighborhood. The zeroth face restricts the later comparison to that
   neighborhood. All face and degeneracy identities hold, and old data
   on a parameter subcomplex stay fixed. `Plan.between` joins any two
   such systems with the same local vertices through a cylinder.
   For field complexes `ApexNet.comparison` uses RayCone vertices
   on every neighborhood at once. Their tips form a coherent diagram
   of apices. `test_apex` identifies its perfect-source image with
   the tips of the tested comparisons. Two flags through incomparable
   neighborhoods have the same long comparison edge, retaining the
   two distinct signed rational tracks in its mixed cells.

   **Assembly from the diagram of local apices.** Import
   `GLCApexGlueTest`. Let K in universe u+1 be a quasicategory with
   `Neighborhood.coneCondition K` and u-small nondegenerate simplices
   in each degree. `ApexGlue.small_cells` makes the total cell type
   u-small, and `small_index` proves the same degreewise bound for
   the entire neighborhood nerve. For field complexes over a field in
   universe u the small colimit theorem therefore applies to both K
   and the diagram of apices. [Assembly](GLCApexGlueJoin.lean) takes
   a supplied colimiting apex cocone to a global colimiting cocone with
   the exact same tip. Each comparison from a local colimit to its
   restriction has the supplied apex leg as its tip. The proof compares
   against an auxiliary small colimit using detection and realization
   of chain homotopy classes on finite subcomplexes. The comparison
   edges have triangles along inclusions. No agreement with a specific
   prescribed higher filler is required.

   For any such paired cones `Joined.initial_iff` proves initiality in
   either direction. For each global target there is a paired apex
   target. [The outgoing comparison](GLCApexGlueCompare.lean) gives a
   simplicial homotopy equivalence between the right mapping space out
   of the apex colimit and the simplicial set of compatible local right
   maps between restrictions of the two global cones. The comparison
   maps preserve the tip simplex exactly. The inverse homotopies are
   in simplicial sets. The choices can depend on the target. A rational
   example with uncountably many labels retains the distinct signed
   tracks on two overlapping windows after testing from the line.
   Perfect-source preservation in Kan spaces for general filtered
   diagrams and stable Ind remain separate questions.

   **Mapping from a perfect complex to the assembled apex.**
   [ApexSplit](GLCApexSplitAssembly.lean) keeps the same size hypotheses.
   The nerve of the neighborhood poset is isomorphic to the lifted nerve
   of a small poset in which every countable set has an upper bound.
   For an actual coherent apex diagram with field colimit q, taking
   split cohomology models of its vertices, arrows and legs gives a
   [strict ordinary colimit](GLCApexSplitModel.lean). The ordinary
   simplicial colimit of maps from a perfect A into these models maps to
   the actual space of maps from A into the tip of q by a
   [simplicial homotopy equivalence](GLCApexSplitInverse.lean).
   The individual comparisons for transitions and legs are homotopies.

   For a parameter with countably many nondegenerate simplices and any
   subcomplex, `windowLift` descends a global parameter map up to
   homotopy when its restriction is homotopic to a specified stage map
   followed by the leg. The new restriction is exactly that stage map
   followed by the actual transition. The final homotopy need not
   realize the supplied boundary homotopy. [The cylinder
   test](GLCApexSplitSupport.lean) keeps both stage endpoints exact.

   The [change of tip](GLCApexSplitRetip.lean) is an edge in the full
   cocone category over the original mapped K-diagram. It preserves and
   reflects initiality. Its new tip is the strict simplicial colimit.
   A triangle on each window has long edge over projection to the
   split model followed by the colimit port. [Pairwise matching
   triangles](GLCApexSplitPairs.lean) use initiality on countable
   windows. The [signed test](GLCApexSplitTest.lean) reads mixed cells
   of the change of tip itself. To prove global preservation it remains
   to contract the compatible outgoing right maps of the new cocone
   for every Kan target cocone. The triangle choices have no asserted
   simultaneous higher coherence. This leaves general filtered
   compactness and stable Ind open.

   **Relative matching when the split colimit is already visible locally.**
   Fix a small simplicial set of cells as above. For each countable
   filtered neighborhood take the chosen field colimit and its split
   cohomology model. The [support test](GLCApexFillSupport.lean)
   asks that every neighborhood enlarge to one whose ordinary leg
   into the strict algebraic colimit of these models is an isomorphism.
   This includes injectivity in every degree. The hypothesis makes
   no demand on Kan-space colimits. Under it, `ApexFill.preserves`
   constructs a coherent colimit of the original diagram which mapping
   from any given perfect complex carries to a colimit in Kan spaces.
   The proof cancels the [strict comparison](GLCApexFillPort.lean)
   up to simplicial homotopy, then uses the actual long edges of
   ApexSplit to obtain cofinally many universal restrictions.

   For each target cocone, `ApexFill.simultaneous` supplies one
   extension operation for compatible outgoing right maps from
   the cocone with strict tip. All prescribed parameter faces stay
   fixed. A [relative cylinder](GLCApexFillRule.lean) adjusts an
   operation to commute with an earlier one along a restriction.
   [Chains of operations](GLCApexFillChain.lean) glue at their union.
   [Finite batches](GLCApexFillBatches.lean) reduce general directed
   gluing to these chains, keeping every possible extra finite batch
   in the induction hypothesis. The result commutes with restriction
   on each output family. Choices may depend on the whole input family.

   [Normal caps](GLCApexFillCap.lean) give examples by closing each
   countable window under the cap, horn fillers and finite cones.
   The [rational test](GLCApexFillTest.lean) reads two unequal signed
   tracks on the common part of incomparable windows in the filled
   family itself. The support test need not hold for a growing union.
   Unrestricted filtered preservation and stable Ind remain open.

   **Bounded-dimensional colimits.** Let k be a field in universe u
   and K a simplicial set in universe u+1. If every nondegenerate
   simplex has dimension below n and the type of nondegenerate
   simplices in each degree below n is small in universe u, every
   diagram from K to the field-complex nerve [has a colimit](GLCLayerBounded.lean).
   A single layer can have infinitely many cells. The proof uses
   `equivShrink` to obtain labels in the coproduct universe.

   The [simultaneous pushout](GLCLayerPushout.lean) attaches copies of
   Δ[m] along copies of ∂Δ[m]. Its boundary maps can identify faces of
   different cells. Outside the old subcomplex, sections of the ordinal
   surjection [recover both the label and the degeneracy map](GLCLayerCells.lean).
   For the [skeletal filtration](GLCLayerSkeleton.lean), `below K m`
   is generated by the simplices of dimension strictly less than m.

   To [combine component colimits](GLCLayerUnion.lean), prepend each
   chosen colimit cocone to a simplex in its component cocone space,
   keeping the varying apex common to all components. Forgetting the
   prepended vertices and projecting to their apexes both lift every
   boundary. This transports contractibility of right mapping spaces
   from the coproduct cocone. The [attachment step](GLCLayerAttach.lean)
   then uses the monic boundary inclusion and the existing pushout theorem.

   The [rational regression](GLCLayerTest.lean) attaches one triangle
   for every nonzero rational coefficient along a single shared
   boundary. Two once-degenerate triangles agree exactly when their
   coefficients and repeated vertices agree.

   **Colimits across all skeleta.** For any increasing sequence of
   subcomplexes exhausting K, the [full cocone simplicial set](GLCUnionLimit.lean)
   is isomorphic to the strict inverse limit of the stage cocone
   simplicial sets. The isomorphism commutes with stagewise restriction.
   Its inverse glues each mixed join simplex at any stage containing
   the input. Compatibility makes this independent of the stage.

   Given colimit cocones at every stage, choose edges from each to
   the restriction of the next. These project to a spine of apexes.
   A [comparison simplex](GLCUnionBridge.lean) contains one mixed
   simplex over every edge, with the diagonal at the next stage
   restricting to the current zeroth face. Both maps, to [cocones on
   K](GLCUnionGlued.lean) and to [cocones on the spine](GLCUnionLift.lean),
   lift every boundary. The second lift proceeds successively, using
   the monic restriction at each stage. Thus [contractibility of right
   mapping spaces transfers](GLCUnionTransfer.lean) in both directions.
   For every coherent extension to the ordinal nerve, the two diagrams
   have the same possible colimit vertices.

   In the field-complex nerve, the [signed telescope](GLCUnionApex.lean)
   of the selected apex maps gives a colimit of the union diagram,
   retaining the adjacent telescope triangles. Applying this to the
   skeleta removes the dimension bound. The type of nondegenerate
   simplices in each degree must still be small in universe u. In
   particular [every lifted indexing simplicial set](GLCUnionTest.lean)
   from universe u admits these colimits for every diagram. The rational
   test uses the nerve of ℕ, with a fresh increasing word at every stage.
   Two diagrams agree through dimension one but differ on a triangle
   with nondegenerate track, retained in the universal cocone.

   Compactness for arbitrary filtered diagrams, a stable Ind-completion
   universal property, and a native Mathlib stability interface remain open.

   An inverse over the projection for M → Ex B and comparison with a
   Quillen weak-equivalence predicate remain open.
   For any fixed target `K`, precomposition `φ* : Hom(G,K) → Hom(F,K)`
   is a quasi-isomorphism exactly when `Hom(Cone(φ),K)` is acyclic.
   This requires a preadditive category linear over a ring and a
   homotopy cofiber for `φ`. The abelian cone criterion applies in the
   category of modules. The signed comparison identifies degree `n`
   cohomology with degree `n−1` cohomology of `Cone(φ*)`. Over ℚ, for
   the zero endomorphism of the degree-zero line and target the line
   in degree −1, the nonzero mapping class in degree −1 obstructs
   exactness in degree 0. The negative identity gives an acyclic result.
   [The identity class test](GLCDgConeContractibility.lean) reduces the
   condition for all targets to the single target `C = Cone(φ)`, under
   the same hypotheses. Exactness of `Hom(C,C)` in degree zero kills
   the class of `𝟙 C`. This is equivalent to a chain homotopy from
   `𝟙 C` to zero. Conversely, signed precomposition with a contraction
   contracts every `Hom(C,K)`. For commutative scalars the identity
   class vanishes precisely when the identity and zero arrows agree
   in the dg model's H⁰ category. Over ℚ the cone of the zero
   endomorphism of the degree-zero line has nonzero identity class,
   and the cone of the negative identity is contractible.
   If the ambient category has a zero object and binary biproducts,
   the distinguished cone triangle identifies this test with invertibility
   of `φ` in Mathlib's homotopy category. Choosing a chain representative
   of the inverse gives a `HomotopyEquiv` with forward map exactly `φ`
   and both inverse homotopies. The regression takes the graded rational
   line `W` with zero differential. The inclusion `W ⟶ W ⊞ Cone(𝟙 W)`
   passes the cone test and has a homotopy inverse. Its nonzero second
   summand prevents it from being a strict isomorphism.
   [The exact segment](GLCDgConeExact.lean) works in a preadditive
   category linear over a field, with a homotopy cofiber for `φ : F ⟶ G`.
   For any target `K`, it proves exactness at the three interior terms of
   `[G,K] → [F,K] → [Cone(φ),K[1]] → [G,K[1]] → [F,K[1]]` in the
   ordinary homotopy category. Taking `K` to be a shift gives adjacent
   degrees. The boundary comes from inclusion into `Cone(φ*)` on H⁰,
   using the signed identification `Hom(Cone(φ),K)[1] ≅ Cone(φ*)`.
   Mathlib's third triangle map becomes minus restriction along the cone
   inclusion. The next rotation also negates its last arrow, so changing
   the sign of the identification at `[G,K[1]]` gives ordinary
   precomposition on both sides.
   A commuting square `φ ≫ b = a ≫ ψ` induces a canonical cone map `c`
   when binary biproducts exist. The boundary is contravariantly natural
   in that square, so `∂φ(a ≫ x) = c ≫ ∂ψ(x)` on homotopy classes.
   The boundary satisfies `∂(x ≫ y) = ∂(x) ≫ y[1]` for every homotopy
   class of target maps `y`. On chain maps the cone comparison gives the
   positive first projection followed by the shifted representative.
   With binary biproducts, Mathlib's third triangle arrow `δ` is the
   negative projection, hence `∂(x) = −(δ ≫ x[1])` after identifying
   the quotient of a shift with the shift of the quotient. For the zero
   endomorphism of the rational line in degree zero, the identity has
   nonzero boundary distinct from `δ`. It restricts to zero on the right
   summand, and postcomposition by the shifted negative identity gives `δ`.
   With the target held fixed, the preceding segment
   `[G[1],K] → [F[1],K] → [Cone(φ),K] → [G,K] → [F,K]` is exact at
   all three interior terms. The proof applies the original sequence
   to `K[−1]` and transports the maps along the linear shift equivalence.
   The incoming boundary acts by precomposition with `−δ`. On the
   rational line the shifted identity gives the same nonzero signed
   class as above. Exactness at the unshifted identity gives a retraction
   of the right cone inclusion for the zero map.
   [GLCDgHZero.lean](GLCDgHZero.lean) forms H⁰ by quotienting closed
   degree-zero arrows by boundaries, checks the two-sided congruence
   using signed Leibniz, and proves compatibility with chain-homotopy
   classes and their composition. The split field inclusion is a dg
   quasi-equivalence: its Hom maps are isomorphisms of complexes and its
   H⁰ functor is essentially surjective.
   [GLCFieldDgLocalization.lean](GLCFieldDgLocalization.lean) proves that
   a quasi-isomorphism between split field complexes is a chain
   isomorphism, then uses the homotopy splittings to show that an arbitrary
   field quasi-isomorphism is a chain homotopy equivalence with the
   original forward map. H⁰ of the ambient and split field dg models
   therefore presents the ordinary derived category, compatibly with
   localization of chain maps.
   [GLCDgMappingInvariance.lean](GLCDgMappingInvariance.lean) transports
   chain homotopies to the full Hom complexes by right composition or
   by signed left composition. Both variables preserve actual homotopy
   equivalences, hence field quasi-isomorphisms, simultaneously as well
   as separately. The audit tests the induced isomorphism in degree −1.
   [GLCDgMappingShift.lean](GLCDgMappingShift.lean) constructs chain
   isomorphisms for shifting either variable, with the same shift in the
   target and the opposite shift in the source, and verifies naturality in the unshifted
   variable. The audit checks an odd source shift on the identity cochain
   over the rationals, where the sign is observable.
   [GLCDgShiftFunctor.lean](GLCDgShiftFunctor.lean) checks that simultaneous
   shifting by `a` acts on degree `n` cochains with sign `(-1)^(a*n)`.
   The signed shift is a strict dg functor, agrees with the ordinary shift
   on chain maps, and is a chain isomorphism on each Hom complex.
   The inverse shift on objects gives essential surjectivity on H⁰,
   so each signed shift is a dg quasi-equivalence.
   [GLCDgShiftComposition.lean](GLCDgShiftComposition.lean) checks that
   the shift-by-sum isomorphism and its inverse commute with every graded
   cochain. It checks the zero comparison and both unit and triple-shift
   associativity equations on the degree-zero comparison cochains.
   The rational smoke test verifies that the signs from two odd shifts
   cancel.
   [GLCDgMappingBiprod.lean](GLCDgMappingBiprod.lean) verifies both
   binary direct sum comparisons as isomorphisms of full Hom complexes.
   The forward and inverse maps use actual biproduct projections and
   inclusions, in variance-appropriate order. Both comparisons are
   natural in the other variable. The audit checks that cross terms
   vanish in degree −1. Next construct finite-family direct sums and
   verify the empty-family case.
   These are dg foundations, not a dg localization, nerve, or stable
   Ind-completion.
3. **Pick the smallest geometric end-to-end test.** Use the torus
   identification of lifted and coarse targets in
   [GLC I §1.5.4](https://arxiv.org/html/2405.03599v3#S1.SS5), with the
   Fourier–Mukai normalization of §1.5.3 as a check. Start by specifying
   which derived moduli objects and kernel need to exist, not by declaring
   the torus equivalence as a field of a structure. The torus removes the
   nilpotent-lift distinction; it does not supply Ran/Hecke or the
   general singular-support argument.

## Split torus calculation and its boundary

[GLC1Torus.lean](GLC1Torus.lean) treats the local algebra behind
[GLC I §§1.5.3–1.5.4](https://arxiv.org/html/2405.03599v3#S1.SS5).
In split coordinates the dual torus has points `ι → Rˣ` for a finite index
type `ι`. The kernel of reduction from dual numbers consists of
`1 + εv`. Conjugation fixes every such point. Thus every polynomial on the
dual Lie algebra is coadjoint-invariant, including each coordinate. By
[Arinkin–Gaitsgory §§11.1.1–11.1.2](https://arxiv.org/pdf/1201.6343v4#page=103),
the local test for nilpotence is equality with the origin on all invariant
polynomials. `chevalley_eq_zero_iff` proves this forces the covector to
vanish and proves the converse over every commutative test algebra.
The audit checks a nonzero square-zero coefficient over the dual numbers.

`chevalley_changeBasis_iff` proves that
pulling a covector back along any invertible linear change of frame
preserves and reflects the zero-fiber test. In finite free coordinates
`baseChangeCovector` applies a map of test algebras to each coefficient.
This respects identities, composition, vector pairing, and evaluation
of every polynomial over the fixed base ring. Any such map preserves
the test. An injective map also reflects it. The audit checks the sign
from inversion and shows why reflection needs care by reducing a
nonzero covector with coefficient ε modulo ε. These statements are local
and require no gluing of torsors.

[GLC1TorusDescent.lean](GLC1TorusDescent.lean) checks the zero-fiber
test for a section already given in a Mathlib sheaf of modules on a
ringed site. In linear charts on a covering family, the test detects
vanishing by sheaf separatedness; the result is independent of the
cover and charts. The rank-one smoke test excludes the unit section.

[GLC1TorusAssociated.lean](GLC1TorusAssociated.lean) supplies these
charts for a classical split torus on a small ringed site. The input
is a sheaf with a restriction-compatible right action of `ι → O(−)ˣ`,
unique transport between any two sections, and a section on each
member of a specified cover. On common refinements the transitions
defined by `q = p · g` commute with restriction and satisfy the cocycle
law. Precomposition with `Ad(g⁻¹)` fixes every covector. For finite `ι`,
`coadjointFrame` identifies the free module sheaf `O^ι` in each chart
with the linear dual of the tangent coordinates.
`TorusAction.matches_iff_existsUnique` proves that the coadjoint overlap
rule holds exactly when the family comes from a unique section of
`O^ι`. The audit checks two rational frames with transition −1.

[GLC1TorusComparison.lean](GLC1TorusComparison.lean) makes gluing
linear over `O(X)` for a fixed object `X` of the site. Scalars act on
each local covector through restriction to its chart. For a framed
cover `D`, `D.matching` is the submodule defined by the coadjoint
overlap equations, and `D.sectionEquiv` identifies it with the global
coordinate sections. The linear comparison `D.changeCover E` preserves
the glued section and respects identities and composition. Whenever a
chart of `E` factors through a chart of `D`, `changeCover_refine`
computes the new covector by restriction along that arrow. Changing
frames alone leaves every covector unchanged. The regression refines
one rational frame to two and checks that the unit covector evaluates
to +1 even in the frame with transition −1.

[GLC1TorusRestriction.lean](GLC1TorusRestriction.lean) treats a base
arrow `g` from `Y` to `X` on the same site. A `FramedCover.ChartLift`
chooses for each chart of `Y` a map into a chart of `X` over `g`.
Chartwise restriction gives a semilinear map of matching families
over `O(X) → O(Y)`. By `glue_restrict`, gluing the restricted family
gives the restriction of the original global section. The map is
independent of the lifts, composes contravariantly and recovers
`changeCover` over the identity. The audit checks both choices of
source frame and projection of the coefficient (2, 3) to 3.

The covers, frames and chart lifts are inputs. General torsor descent
remains open.

[GLC1TorusHorizontal.lean](GLC1TorusHorizontal.lean) checks the
single-point argument on the affine line over a characteristic-zero
field `k`. In the free coadjoint coordinates the trivial connection
applies the universal Kähler differential to each polynomial. It
satisfies the Leibniz rule. Contracting with the coordinate vector
field recovers the polynomial derivative and agrees with
[the operator on D(X)](GLCAffineOperator.lean) on polynomial inputs.
`horizontal_iff_derivative` proves that the connection vanishes exactly
when every coordinate has zero polynomial derivative.
In characteristic zero these are exactly the constant tuples, so
`horizontalEval` identifies them linearly with the fiber at any
`k`-rational point. For a split torus of finite rank,
`chevalley_at_iff` applies the invariant-polynomial test to the
evaluated covector and detects global vanishing under this
horizontality hypothesis.
The audit checks the unit covector at 2 and the need for horizontality.
The nonzero section with coefficient `X − a` passes the test at `a`
but has derivative 1.

In positive characteristic the coordinate calculation changes.
[Finite Taylor projection](GLCAffineTaylor.lean) formalizes the
one-variable calculation in Katz, *Nilpotent connections and the
monodromy theorem* (1970), [proof of Theorem 5.1, formulas
(5.1.2)–(5.1.6) and the Taylor inverse](https://www.numdam.org/item/PMIHES_1970__39__175_0.pdf#page=18).
For a field k of characteristic p > 0, take any k[X]-module M
with its compatible k-action and a k-linear connection ∇ along
d/dX in the sense of `GLCAmitsurConnection.Connection`. Assume
∇ iterated p times kills every element. With S the image of
coefficient-preserving substitution X ↦ X^p, the S-linear map

    P(m) = ∑_{0 ≤ i < p} (-X)^i ∇^i(m) / i!

fixes H = ker ∇ and has image H. Differentiation cancels
successive terms, leaving only a multiple of ∇^p(m).
[The decomposition](GLCAffineTaylorDecomposition.lean) identifies
the p copies of H with M over S by summing X^i hᵢ. The inverse
takes m to the coefficients P(∇^i(m)) / i!. No freeness or
finiteness of M and no perfectness of k are assumed. Over 𝔽₃
the audit checks P(X⁵ + X³ + X) = X³ and recovers X³ in the X²
slot of X⁵ + X³. This local algebra calculation does not construct
a sheaf equivalence or prove global Cartier descent.

[Affine Cartier equivalence](GLCAffineCartierEquivalence.lean)
packages this one-coordinate case of [Katz, Theorem 5.1, pp. 190–191](https://www.numdam.org/item/PMIHES_1970__39__175_0.pdf#page=17).
For any field k of characteristic p > 0, `GLCAffineCartier.equivalence`
identifies the category of k[Y]-modules with the category of
k[X]-modules carrying a k-linear Leibniz connection along d/dX
with ∇^p = 0. Morphisms upstairs are k[X]-linear and intertwine ∇.
The field and the module carriers lie in the same Lean universe.

* [The functors](GLCAffineCartier.lean) extend scalars from
  S = k[X^p] and take the horizontal kernel. On k[X] ⊗_S M
  the operator sends f ⊗ m to f′ ⊗ m. Its p-th iterate vanishes.
* [The unit](GLCAffineCartierUnit.lean) sends m to 1 ⊗ m.
  The regular Taylor projection takes values in S. Tensoring it
  with the identity gives the inverse on the horizontal submodule.
* [The counit](GLCAffineCartierCounit.lean) sends f ⊗ h to f h.
  It is horizontal and surjective by the Taylor expansion. Its kernel
  has no nonzero horizontals by the unit calculation, so nilpotence
  implies injectivity. Both comparisons are natural.
* The triangle identity is checked on pure tensors. The final
  equivalence transports the base category along k[Y] ≃ S. Lean
  writes both polynomial rings as `k[X]`. The variable Y acts as X^p
  on the kernel and the coefficients stay fixed. Over 𝔽₃ the audit
  checks that Y takes the horizontal generator to X³ and that the
  counit takes X² ⊗ X³ to the nonzero element X⁵.

This uses coefficient-preserving substitution even over imperfect
fields. It does not assert an absolute Frobenius formula or a
global equivalence on arbitrary smooth schemes.

[Restriction to the punctured line](GLCAffineCartierOpen.lean)
uses the full subcategories in which the identity map is an
`IsLocalizedModule` at powers of Y downstairs and X upstairs.
In the Taylor coordinates, multiplication by X^p acts by Y on
each of p copies of the horizontal kernel. Thus the two localization
conditions correspond. `GLCAffineCartier.Punctured.onOpen` restricts
the affine equivalence, retaining its horizontal morphisms, unit
and counit.

[The Laurent example](GLCAffineCartierLaurent.lean) takes the actual
localization of k[X] at X with the extended derivative. Clearing a pole
of order n by the horizontal X^(pn) proves that the p-th iterate still
vanishes. Coefficient-preserving substitution Y ↦ X^p maps the downstairs
localization into the horizontal kernel. Over 𝔽₃ the audit feeds Y⁻¹
through this map and tests the restricted counit on X² ⊗ X⁻³, obtaining
X⁻¹ ≠ 0 with derivative −X⁻². This is a restriction to already localized
modules in a single coordinate. Gluing over multiple charts remains open.

[Inversion on the overlap](GLCAffineCartierInversion.lean) uses
σ(X) = X⁻¹ on the actual localization. Here Y = X⁻¹ denotes the
*other chart* coordinate. The same coefficient-preserving substitution
φ on each chart commutes with σ. The chain rule reads
σ(∂f) = −X² ∂(σf), expressing ∂/∂Y in the X chart.

* [Laurent scalar actions](GLCAffineCartierAction.lean) extend the
  Leibniz identity to all poles on an already localized module.
  [Transitions](GLCAffineCartierTransition.lean) are additive maps
  semilinear for σ. With the chain rule they restrict to horizontal
  kernels, where the scalar action is through φ.
* [Tensor extension](GLCAffineCartierOverlap.lean) sends a ⊗ m to
  σ(a) • (1 ⊗ f(m)) for a downstairs transition f. The proof checks
  balancing, the chain rule, and the square for the horizontal unit.
  [The counit square](GLCAffineCartierSquares.lean) compares this
  construction on kernels with the original transition on sections.
  Both operations preserve inverse pairs. The 𝔽₃ audit checks the
  unit at a pole and evaluates X² ⊗ X⁻³ before and after inversion,
  giving X⁻¹ ≠ 0 and X with derivative 1.

[Chart localization](GLCAffineCartierLocalization.lean) constructs the
p-flat connection on Mathlib's `LocalizedModule` at X for every chart
module P. The operator is linear over k[X^p], so it can be localized
using [horizontal denominators](GLCAffineCartierDenominators.lean).
Clearing such a denominator proves the Leibniz rule, vanishing p-th
iterate and uniqueness. This allows X-torsion in P.

[Localization of the horizontal kernel](GLCAffineCartierKernel.lean)
identifies H(P)[Y⁻¹] with H(P[X⁻¹]), where Y now denotes the downstairs
variable acting by X^p. For a localized horizontal section, the derivative
of its numerator may only vanish after localization. Another power of X^p
kills that derivative while preserving the fraction.
[The comparison](GLCAffineCartierRestriction.lean) is linear over
k[Y,Y⁻¹], uses coefficient-preserving substitution on inclusion into
P[X⁻¹], and is natural for horizontal maps. The 𝔽₃ regression sends
1/Y to the nonzero horizontal fraction 1/X³ in the regular chart.

[Localization functors](GLCAffineCartierLocalFunctors.lean) package
the kernel comparison as a natural isomorphism. Its
[scalar-extension counterpart](GLCAffineCartierScalar.lean) is obtained
by inserting the affine unit and applying the punctured counit.
The triangle identities give the two commuting squares `local_unit`
and `local_counit`.

[Laurent tensors](GLCAffineCartierLaurentTensor.lean) realize the
punctured functor on a downstairs Laurent module N as
k[X,X⁻¹] ⊗_{k[Y,Y⁻¹]} N along Y ↦ X^p. The alias `LaurentBase`
distinguishes this scalar action from ordinary multiplication.
[The comparison](GLCAffineCartierPullback.lean) identifies this tensor
for N = M[Y⁻¹] with the localization at X of affine pullback of M.
It is Laurent-linear and natural, with connection b ⊗ x ↦ b′ ⊗ x.
The 𝔽₃ audit checks the unit on 1/Y and the localized counit on the
same tensor, giving the nonzero fraction 1/X³ on the regular line.

[Two-chart Cartier matching](GLCAffineCartierPairs.lean) proves
`GLCAffineCartier.TwoChart.matchingEquivalence` for supplied descent
data on the two polynomial charts. A [chart](GLCAffineCartierChart.lean)
includes a chosen overlap object and an isomorphism to its actual
localization. The identity presentation is available as `canonicalChart`.
The two restriction comparisons transport these presentations, including
the affine and overlap components of the unit and counit.

A [matching pair](GLCAffineCartierMatching.lean) has mutually inverse
transitions. They are semilinear for inversion and on the connection side
obey the chain rule with factor −X². Morphisms respect the presentations
and commute with both transitions. Their affine components determine
them. Scalar extension sends b ⊗ m to σ(b) ⊗ f(m) across the overlap.
The inverse functor restricts the transition to the two horizontal kernels.
The unit and counit commute with the transitions and satisfy the triangle
identity in the matching category.

[The line example](GLCAffineCartierPairLine.lean) uses the transition
m(X) ↦ X⁻¹ m(X⁻¹) in the receiving coordinate. Over 𝔽₃ the audit checks
the nonzero horizontal frame with factor X⁻³, the reverse transition
and the unit–counit composite on that frame.

[Module sheaves from matching pairs](GLCAffineCartierModel.lean)
constructs a sheaf of modules on the glued two-chart projective-line
model from each supplied downstairs pair. The [scheme intersection](GLCAffineCartierIntersection.lean) is Spec of the Cartier localization,
with the two maps given by X and X⁻¹. Both [pullback comparisons](GLCAffineCartierSheaf.lean) identify the restricted tilde modules with
the tilde of the zero chart’s Laurent module. The infinity comparison
applies the supplied inverse transition to the localized numerator.

The [equalizer](GLCAffineCartierGlue.lean) matches sections on each
open. A [restriction lemma](GLCAffineCartierOpenUnit.lean) for arbitrary
modules gives chart recovery without a freeness assumption.
`recover_transition` checks that the recovered frames agree on the
intersection. For prescribed chart numerators, `global_iff` tests
existence and uniqueness of a global section by the original matching
equation. The audit checks the [simple pole](GLCAffineCartierNumerator.lean)
over 𝔽₃ and rules out matching it with zero.

[Chartwise p-flat connections](GLCAffineCartierTransport.lean)
start with a supplied pair of differential modules in characteristic p.
[Forgetting the operators](GLCAffineCartierFrames.lean) retains the
localization frames. To extend each operator to [germs](GLCAffineCartierGerms.lean),
clear a denominator s by sᵖ. The same argument controls torsion.
The [section operators](GLCAffineCartierSections.lean) on all affine
opens commute with restrictions, have zero p-th iterate, and satisfy
the [Leibniz rule](GLCAffineCartierLeibniz.lean) for arbitrary regular
functions. The scalar derivative is additive, obeys the product rule
and kills constants.

The two [overlap equations](GLCAffineCartierOverlapSheaf.lean) hold
on all opens by a [local fraction test](GLCAffineCartierCovariance.lean).
For Y = X⁻¹ we have dX = −X² dY. In the dY frame, the form-valued
equalizer therefore multiplies the zero-chart comparison by −X².
The [matched operator](GLCAffineCartierMatched.lean) gives
`GLCAffineCartier.Regular.nabla` on every open of the glued model.
It is additive, commutes with restriction, and projects to the two
chart derivatives. The actual chart recovery isomorphisms intertwine
the transported operators in both directions. On each polynomial chart
[`tilde_horizontal_iff`](GLCAffineCartierRegular.lean) detects
horizontality of a module map on its associated sheaf. The
[𝔽₃ test](GLCAffineCartierExample.lean) differentiates X times a
horizontal generator on the open image of the zero chart of the
Cartier pullback of the simple-pole line.

The Leibniz and p-flatness conditions here use the two chart coordinates.
The [scalar derivation](GLCAffineCartierUniversalLine.lean) differentiates
actual regular functions into the [glued form line](GLCAffineCartierOneForms.lean).
In the Laurent coordinate X the second parameter is Y = X⁻¹. The
[chain rule](GLCAffineCartierJacobian.lean) on arbitrary chart opens
uses dX = −X² dY, so the zero-chart coefficient acquires the same
factor as in the connection target.

[Universality](GLCAffineCartierUniversal.lean) holds against every module
sheaf on this model. Relative derivations are additive on sections,
satisfy Leibniz, commute with restriction and kill field constants on
chart subopens. Each chart open is principal, so [clearing a single
denominator](GLCAffineCartierFraction.lean) determines the factorization
from the image of the coordinate differential. These local maps
[glue uniquely](GLCAffineCartierPatchMaps.lean).
The [connection symbol](GLCAffineCartierSymbol.lean) identifies the
previous form target with the tensor product of this universal line and
the glued module through the [bilinear universal property](GLCAffineCartierBilinear.lean).
[The resulting pairing](GLCAffineCartierTensorLine.lean) satisfies
∇(ax) = da ⊗ x + a∇x on every open. Both universal properties are
stated directly for scheme module sheaves on the two-chart model in
positive characteristic.

[Matching maps](GLCAffineCartierNaturality.lean) induce maps of the
two [glued sheaves](GLCAffineCartierRealization.lean), with the −X²
factor retained on the form side. For such a map,
[commutation on every open](GLCAffineCartierHorizontal.lean) is equivalent
to a [unique lift](GLCAffineCartierForget.lean) to a map of the matching
connection data. The proof [tests the two projections](GLCAffineCartierDetection.lean)
on image opens, where each chart section lifts.

The [unit and counit](GLCAffineCartierRoundTrip.lean) of the matching
equivalence give natural isomorphisms after sheaf realization. Their
projections are the pushforwards of the tilde maps of the affine unit
and counit. The counit is an isomorphism of [sheaves with operators](GLCAffineCartierOperatorSheaf.lean)
and acts on both the module and its explicit form target.

The [presented Cartier equivalence](GLCAffineCartierSignedEquivalence.lean)
keeps the chosen chart data on objects. Its [module arrows](GLCAffineCartierPresented.lean)
can be taken to be **all** sheaf maps between the glued objects.
Every such map has a [unique matching lift](GLCAffineCartierFull.lean).
Indeed, on each affine chart, [global numerators](GLCAffineCartierNumerators.lean)
give back the module map, even for infinitely generated modules.
A section vanishing on D(f) is killed by a power of f, with one exponent
sufficing by compactness of Spec. This clears denominators in the proof
that global sections of the associated module are all numerators.

The [two restrictions](GLCAffineCartierRestrictionMaps.lean) induce the
same map on the Laurent overlap. [Testing on numerators](GLCAffineCartierRecoveredSquare.lean)
gives the transition square, which [extends to all fractions](GLCAffineCartierLaurentMaps.lean)
by cancellation of the inverted scalar. `restrictionEquiv` identifies
a sheaf map with its compatible chart maps. Its inverse uses the
equalizer lift, and the two projections detect equality.

On the connection side [`presented_iff`](GLCAffineCartierFullHorizontal.lean)
reduces the condition on an arbitrary sheaf map to ∇′f = (id ⊗ f)∇ on
every open. No matching lift is required as input. Even for maps into
the ambient category of sheaves with operators, the form component of
a horizontal square between these objects is forced by its base map.
The F₃ test recovers the unique lift of minus the identity and checks
that it negates a nonzero derivative on the pole example.
The [tensor map](GLCAffineCartierTensorArrow.lean) uses the signed
twist −2 and is defined for every map of the underlying sheaves. It
[agrees with the glued form map](GLCAffineCartierTensorDescent.lean)
for every matching module map, by comparing the two Leibniz symbols
on each chart. The unit and counit recover the preceding natural
isomorphisms, including the counit map on forms. The F₃ pole example
tests a section with nonzero derivative through this signed counit.

For ordinary modules, [`image_iff`](GLCAffineCartierImage.lean) characterizes
the essential image on the glued projective line. A module sheaf belongs
exactly when its two chart pullbacks are each isomorphic to the associated
sheaf of some polynomial module. The full subcategory `OnCharts` requires
only existence. The realization gives an equivalence onto this subcategory.

To [recover the transition](GLCAffineCartierReadTransition.lean), compare
the chart frames after pullback to their intersection. On the infinity
side [restrict scalars by inversion](GLCAffineCartierReframe.lean), so
the [overlap isomorphism](GLCAffineCartierOverlapIso.lean) becomes Laurent-linear.
The transposed chart frames then [lift into the equalizer](GLCAffineCartierReconstruction.lean).
The lift is an isomorphism on every subopen of either chart and recovers
both original frames. Over F₃ the test transports a nonzero global section
of the quadratic twist through this reconstruction and reads back X² + X.

For a module sheaf M with a p-flat operator on each chart pullback,
[`onCharts_flat_iff`](GLCAffineCartierAdmissible.lean) identifies the
condition for horizontal affine presentations with the same `OnCharts`
condition. Read each [operator on polynomial numerators](GLCAffineCartierReadFlat.lean).
Its Leibniz rule and vanishing p-th iterate hold on the module, and
clearing denominators by p-th powers gives agreement on every chart open.

The remaining test in [`admissible_iff`](GLCAffineCartierAdmissible.lean)
is that for some such frames the [recovered transition](GLCAffineCartierFlatFrames.lean)
e from infinity to zero satisfies e∇ᵧ = −X²∇ₓe on Laurent sections.
The [inverse equation](GLCAffineCartierFlatTransition.lean) follows by
semilinearity. This condition is necessary and sufficient for a
[realization](GLCAffineCartierFlatRecovery.lean) with a sheaf isomorphism
horizontal on both chart pullbacks. Necessity uses [recovery of the
original backward transition](GLCAffineCartierReadBack.lean).

[Transport the operator](GLCAffineCartierRebase.lean) back to M, keeping
the glued form target. Its [pairing](GLCAffineCartierRecoveredTensor.lean)
represents tensor by the signed twist −2 and satisfies the Leibniz formula.
The signed equation on every open is equivalent to [horizontality on
both charts](GLCAffineCartierFlatArrows.lean), independently of the two
recoveries. Over F₃ the pole example checks that a nonzero derivative
survives a fresh recovery.

Over a field of characteristic p > 0, [`cartier`](GLCAffineCartierOnCharts.lean)
equates the full subcategory `OnCharts` of module sheaves with
[`FlatSheaf`](GLCAffineCartierFlatSheaf.lean). On the module side both
chart pullbacks must be isomorphic to associated modules. On the connection
side the two p-flat chart operators must also satisfy the existence and
transition condition above. Neither side stores chosen presentations.
Arrows on the connection side are sheaf maps horizontal on both charts.
The [unit and counit formulas](GLCAffineCartierChartTrips.lean) express
each round trip in terms of chart recovery and the coefficient-preserving
Cartier comparison for Y ↦ Xᵖ.

The [signed operator](GLCAffineCartierChartSigned.lean) acts on the
original sheaf with target representing tensor by the signed twist −2.
Its [fully faithful realization](GLCAffineCartierChartOperators.lean)
determines the form map from the underlying sheaf map.
[`signedCartier`](GLCAffineCartierChartCounit.lean) gives the equivalence
onto the full subcategory of operators isomorphic to these realizations.
The F₃ test lifts a nonconstant section through the counit and checks
that its nonzero derivative returns to the original derivative.

The input here is a pair of flat chart operators on the actual pullbacks.
Relating arbitrary intrinsic sheaf connections to that input still needs
restriction and chart compatibility theorems. Replacing `OnCharts` by an
intrinsic quasi-coherence condition needs the affine associated-module
criterion and locality. No identification with Proj is used.

[GLC1TorusPunctured.lean](GLC1TorusPunctured.lean) extends the
single-point argument to the punctured line `D(X)`. For every element
of `Localization.Away X`, write it as `p/X^n`. If `derivAwayX` vanishes,
the Leibniz rule gives `X p′ = n p`. Comparing coefficients in
characteristic zero forces `p = c X^n`, so the section is constant.
For free coadjoint coordinates, evaluation at any nonzero
`k`-rational point is a linear equivalence from the kernel of the
coordinatewise derivation to the fiber. Thus the Chevalley test there
detects zero among horizontal covectors. The audit proves that
`X⁻¹` is outside the polynomial image and has nonzero derivative.
In particular `X⁻¹ − 1` vanishes at 1 without being horizontal.

[GLC1TorusDifferentials.lean](GLC1TorusDifferentials.lean) compares
this coordinate test with the full relative Kähler differential.
For any commutative ring `k` and `S = k[X, X⁻¹]`, a derivation into
an `S`-module is determined by its value on `X`. Clearing denominators
reduces this assertion to the polynomial case. Hence contraction with
`derivAwayX` gives an `S`-linear equivalence from `Ω[S⁄k]` to `S`,
with inverse `a ↦ a • dX`. In particular `ds = 0` exactly when
`derivAwayX k s = 0`. Over a characteristic-zero field this transfers
the single-point Chevalley test to the trivial connection on the
punctured line. The inverse Leibniz rule gives `d(X⁻¹) = −X⁻² dX`.
The audit checks that `X − X⁻¹` vanishes at 1 while the coefficient
of its differential there is 2.

[GLC1TorusLogarithmic.lean](GLC1TorusLogarithmic.lean) checks a
separate rank-one example on `D(X)`. In the standard frame the
connection is `∇s = ds + s X⁻¹ dX`. It satisfies the Leibniz rule and
`d(Xs) = X ∇s`. Since `X` is a unit, multiplication by `X` identifies
this connection with the trivial one. Over a characteristic-zero
field `k`, the horizontal subspace is exactly the `k`-span of `X⁻¹`.
Evaluation at a nonzero point `a` is a linear equivalence with inverse
`b ↦ ab/X`. The audit rejects every nonzero rational constant, checks
that `X⁻¹` is horizontal and verifies that the value 3 at 2 extends
to `6/X`. This calculation uses a chosen connection form on the free
line and makes no assertion about general connections.

[GLC1TorusResidue.lean](GLC1TorusResidue.lean) varies the scalar
residue `r` in the connection `ds + r s dX/X` on the same free line.
Contraction with `derivAwayX` reduces horizontality to `X s′ + r s = 0`.
For any representative `s = p/X^n`, this gives `X p′ + r p = n p`.
The equivalence `residue_zero_iff_coeff` says that each nonzero
coefficient of `p` at degree `i` must satisfy `i + r = n` in the base
field, and that this condition suffices. In characteristic zero the
only possible Laurent exponent is therefore `−r`. The kernel is zero
exactly when the residue lies outside the image of the integers.
In particular `ker_residue_half` proves vanishing for `r = 1/2` over
`ℚ`. The audit contrasts the residues 1 and 1/2 on `X⁻¹` and checks
that `1 + X⁻¹` is horizontal for no rational residue.

[GLC1TorusHalf.lean](GLC1TorusHalf.lean) proves bijectivity over ℚ
for nonintegral residues. For a form `(p/X^n) dX/X`, `residuePrimitive`
divides each coefficient in the support of `p` by its nonzero weight
`i − n + r`. At integral residue `z`, `resonantCoeff` reads exponent
`−z` via Mathlib’s canonical equivalence from the localization to
Laurent polynomials. It vanishes on the logarithmic coefficient of
every image and takes value 1 on that of `X^(−z) dX/X`. This proves
an obstruction to surjectivity without computing the full cokernel.
The audit checks `X/X³` and the excluded form `X⁻² dX/X` at residue 2,
as well as the primitive `−2 X⁻¹` for `X⁻¹ dX/X` at residue 1/2.

[GLCProjectiveLineOverlap.lean](GLCProjectiveLineOverlap.lean) computes
restriction of the regular module’s tilde sheaf from `Spec k[X]` to
`D(X)` as the inclusion into the Laurent ring. The scheme automorphism
of `D(X)` acts on functions by `X ↦ X⁻¹`. Multiplying the pulled-back
coefficient by the unit `X^z` gives an involutive transition on sections,
semilinear for that pullback. By `Overlap.matching_iff`, the restricted
polynomial sections agree precisely when `p(X) = X^z q(X⁻¹)`. At exponent
two the audit matches `X² + X` with `1 + X` and sends `X⁻¹` to `X³`.

[GLCProjectiveLineGluing.lean](GLCProjectiveLineGluing.lean) uses
Mathlib’s `Scheme.GlueData` to glue two copies of `Spec k[X]` along
`D(X)` via that inversion. The two open immersions cover the resulting
scheme `TwoChart.model k`. Their scheme pullback is isomorphic to
`D(X)`, with the two projections given by inclusion and inversion
followed by inclusion. On the intersection the audit reads `X² + X`
from the second chart as `X⁻² + X⁻¹` and compares both projections
with the degree-two transition.

[GLCProjectiveLineTwist.lean](GLCProjectiveLineTwist.lean) gives
module-sheaf gluing data for the integer twist on this cover. Each
chart carries the tilde of the regular module. On their common open,
the infinity projection already incorporates inversion. The isomorphism
between the two pullbacks multiplies by `X^z` in the chosen frames,
and its inverse multiplies by `X^(−z)`. The diagonal and cocycle laws
hold as equalities of sheaf maps. For numerators pulled back by the
adjunction unit, `Twist.matching_iff` recovers `p(X) = X^z q(X⁻¹)`.
The audit tests the pair `X² + X` and `1 + X` and the reverse map.

[GLCProjectiveLineEqualizer.lean](GLCProjectiveLineEqualizer.lean)
constructs an actual module sheaf on `TwoChart.model k`. It takes the
equalizer of two maps from the product of the chart pushforwards to
the pushforward from the common open. Each map uses the corresponding
pullback adjunction unit. The infinity branch also applies the twist
transition. Evaluation preserves finite limits, so every matching pair
on any open comes from a unique section. Both projections commute with
restriction. For prescribed polynomials, `Equalizer.global_iff` tests
this unique lifting property by the Laurent equation. The audit lifts
`X² + X` and `1 + X` in degree two.

[GLCOpenModuleCriterion.lean](GLCOpenModuleCriterion.lean) proves a
restriction test for an open immersion `j`. If `M → j_* N` is bijective
on sections over every open inside the image of `j`, its adjoint
`j^* M → N` is an isomorphism. In
[GLCProjectiveLineCharts.lean](GLCProjectiveLineCharts.lean), over an
open in one chart the other chart meets it entirely in the overlap.
The test gives `Charts.zeroIso` and `Charts.infinityIso` from the
equalizer projections to the regular tilde modules. After identifying
the two iterated pullbacks, `Charts.transition` proves that the map
from the infinity frame to the zero frame is the specified twist.
The audit sends the numerator `1 + X` to `X² + X` through these maps.

[GLCProjectiveLineSections.lean](GLCProjectiveLineSections.lean)
identifies the additive group of global sections with the Laurent
matching module of [GLCProjectiveLineMatching.lean](GLCProjectiveLineMatching.lean).
`Sections.globalEquiv_smul` computes the action of a global function
by its two polynomial restrictions. The matching module itself is
linearly equivalent to polynomials of degree at most `n` for a
nonnegative twist `n`, and vanishes for negative twists.

[GLCProjectiveLineBase.lean](GLCProjectiveLineBase.lean) glues the
two chart morphisms to `Spec k` because inversion fixes constants.
`Sections.globalModule` restricts scalars on the sheaf's global
sections along the resulting map from `k` to global functions.
Open `GLC1.ProjectiveLine.Sections` to use this scoped instance.
With the sign convention `p(X) = X^z q(X⁻¹)`,
`globalLinearEquiv` is the base-linear matching equivalence. For
`z = n ≥ 0`, `globalDegreeEquiv` reads the polynomial of degree at
most `n` on the zero chart. Its inverse glues `p` to
`p.reverse * X^(n - p.natDegree)` at infinity. The global section
space has dimension `n + 1`, and `global_negative` proves vanishing
for every `z < 0`. The audit lifts `X² + X` to a nonzero section
and checks vanishing at `−1`. These results concern the glued model.
Comparison with Proj and its twisting sheaf remains open.

[GLCProjectiveLineCech.lean](GLCProjectiveLineCech.lean) computes the
first Čech quotient of this two-chart presentation. The difference
`(p,q) ↦ p(X) − X^z q(X⁻¹)` has kernel `matching k z`. Its image
`k[X] + X^z k[X⁻¹]` consists exactly of Laurent polynomials whose
coefficients vanish for `z < m < 0`. Indeed the zero chart supplies
every monomial with `m ≥ 0`, and the infinity chart supplies those
with `m ≤ z`. The quotient has basis the remaining classes of `X^m`
and dimension `max(−z−1, 0)`.

[GLCProjectiveLineCechSections.lean](GLCProjectiveLineCechSections.lean)
evaluates the two maps in the equalizer presentation on sections of
the chart pushforwards. `Cech.sectionDifference_polynomial` uses the
transition between the actual chart trivializations.
`Cech.compare_difference` works for every pair of sections, and
`Cech.sectionNormalForm` gives the base-linear coefficient comparison
on their Čech quotient. The audit checks independence of the classes
of `X⁻²` and `X⁻¹` in this section quotient at twist `−3` and checks
dimension zero at `−1`. The comparison below uses the connecting
map associated to the actual two-chart resolution.

[GLCProjectiveLineResidue.lean](GLCProjectiveLineResidue.lean) proves
Čech-level residue duality for every `n ≥ 0`. It pairs global sections
of twist `n` with the first Čech quotient of twist `−n−2`.
`Residue.pairing_mk` reads the coefficient of `X⁻¹` in the product of
the zero-chart polynomial and a Laurent representative. The infinity
chart gives the same result after changing frame. The coefficient
vanishes separately on `k[X]` and `X^(−n−2) k[X⁻¹]` after multiplication
by the global section. Adding an actual section boundary thus preserves
the value. The dual bases pair `X^i` with the class of `X^(−1−i)`.
`Residue.pairing` and `Residue.transpose` identify each space linearly
with the dual of the other. At `n = 1` the audit pairs `2 + 3X` with
`5X⁻¹ + 7X⁻² + 11X⁻³ + X⁴` and obtains `31`.

[GLCProjectiveLineResolution.lean](GLCProjectiveLineResolution.lean)
proves `Resolution.shortExact` in the abelian category of module
sheaves on the glued scheme. For the two chart inclusions `j₀, j∞`
and common open inclusion `i`, the sequence is

```
0 → L_z → j₀* O × j∞* O → i* O → 0.
```

Here the regular tilde lines give the chart frames and the zero frame
identifies the overlap line. The differential subtracts the infinity
restriction after the twist transition. Its kernel is the defining
equalizer. For a germ at `x`, intersect a representative's open with
a chart containing `x`. The opposite chart then restricts bijectively
to the overlap there, giving a lift with the appropriate sign.
`Resolution.stalk_surjective` records surjectivity on the underlying
abelian-group stalks. At `z = −3` the audit checks this together with
failure of surjectivity on global sections. The class of `X⁻¹`
obstructs a global lift for every `z < −1`.

### Sheaf cohomology of the twists

The pin defines [`CategoryTheory.Sheaf.H`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean)
by Ext from the constant integer sheaf. We take the underlying abelian
sheaves, using the standard Ext universe. [`short_exact`](GLCProjectiveCohomologyResolution.lean)
checks exactness there, including local surjectivity. The general
[connecting map](GLCProjectiveCohomologyConnecting.lean) composes a
section with the extension class. Its kernel is the image on sections.
Surjectivity follows if the middle term has vanishing H¹, and
`vanish_next` gives the higher-degree criterion.

The acyclicity inputs are proved in this model.

* For an abelian sheaf on a Noetherian space, suppose the difference
  from sections on U and V onto sections on U ∩ V is surjective for
  every pair of opens. For a short exact sequence with this sheaf as
  kernel, [adjusting and gluing lifts](GLCProjectiveCohomologyGlue.lean)
  makes the last map surjective on every open. We construct
  [enough injectives](GLCProjectiveCohomologyInjectives.lean) and
  prove [surjectivity of restrictions](GLCProjectiveCohomologyFlasque.lean)
  for injective sheaves. The cokernel of an embedding into an injective
  therefore has surjective restrictions too. [`acyclic_of_pairs`](GLCProjectiveCohomologyAcyclic.lean)
  uses dimension shifting to prove vanishing in all positive degrees.
* On the affine line every open is principal. [Partial fractions](GLCProjectiveCohomologyFractions.lean)
  split a section on D(fg) between D(f) and D(g), allowing common
  factors via the identity a x² + b y² = x y for suitable a, b in k[X].
  The difference property [passes to open restrictions and ordinary
  direct images](GLCProjectiveCohomologyOpen.lean). This proves
  [`charts_acyclic` and `overlap_acyclic`](GLCProjectiveCohomologyVanishing.lean)
  for the two actual terms of the resolution on the glued model.

[The comparison](GLCProjectiveCohomologyComparison.lean) identifies H⁰
with matching sections and H¹ with the first Čech quotient, additively.
The coordinates of the connecting class of a section are exactly its
Laurent coefficients at z < m < 0. All degrees ≥ 2 vanish.
[The section and residue formulas](GLCProjectiveCohomologyResidue.lean)
give H⁰ as polynomials of degree ≤ z for z ≥ 0 and zero otherwise.
H¹ vanishes exactly for z ≥ −1. At z = −2 the trace reads the
coefficient of X⁻¹ in the dX frame. The F₃ tests check trace one for
dX/X and the signed pair (1, −1) at z = −3.

These are additive isomorphisms for individual sheaf cohomology groups.
The bounded resolution below uses the same vanishing criterion for
the two terms of the ordinary pushed complex in characteristic p.

### Differential line on the two charts

`GLCProjectiveLineForms` computes Kähler pullback over a field using
`KaehlerDifferential.map`. The Laurent ring is the localization at
powers of X. Formally étale base change of the polynomial differential
module gives its dX frame. For Y = X⁻¹, inverse Leibniz gives
dY = −X⁻² dX. In the frames dX and −dY the transition from infinity
to zero is therefore X⁻², with the same convention as the twist above.

`GLCProjectiveLineFormGluing` uses the tilde of Ω[k[X]/k] on each chart.
`projection_coordinate` and `read_restrictForm` identify the restriction
of every chart differential with algebraic pullback on the Laurent
overlap. `change_comparison` intertwines the transition maps with those
of twist −2 on every ordered pair of charts. `realized_change` proves
that the chart isomorphisms of the glued twist sheaf realize this
differential gluing. The audit checks Y dY ↦ −X⁻³ dX and inversion
of dX/X over ℚ.

Over any field the [signed comparison](GLCAffineCartierSignedIso.lean)
is an isomorphism of actual scheme module sheaves from the twist −2
equalizer to the glued line of forms. Its [chart pullbacks](GLCAffineCartierSignedCharts.lean)
send the two unit frames to dX and −dY. Thus the infinity-to-zero
transition is X⁻², whereas the [reverse change](GLCAffineCartierSign.lean)
from dX to the unsigned dY frame is −X². The
[overlap square](GLCAffineCartierTwistSquare.lean) uses the scheme
isomorphism between the two presentations of the intersection.

In positive characteristic [transporting the derivation](GLCAffineCartierCanonicalTensor.lean)
makes this twist universal for relative derivations on the model.
The existing target of ∇ represents tensoring the presented module
with that line via restriction-compatible bilinear maps. For
[horizontal morphisms](GLCAffineCartierSignedMaps.lean) the map on
targets acts by the identity on the twist factor. The F₃ test reads
the differential of Y in the signed infinity frame and checks its
coefficient is −1, distinct from both 0 and 1. This uses the two-chart
model throughout. A comparison with Proj, sheaf Serre duality and
Cartier descent for arbitrary unpresented sheaves remain outside this result.

### Two-chart Čech–de Rham calculation

`GLCProjectiveLineDeRham` builds a `HomologicalComplex₂` over any
field k. The Čech maps are the actual section differences for twists
0 and −2. The other maps are Kähler derivatives in the chart and
overlap frames. `restrict_D` checks each restriction and `square`
proves commutation. In particular dY has coefficient −1 in the
infinity frame −dY. The audit checks δ(0, dY) = X⁻² dX over ℚ.

The explicit total complex `total` uses s ↦ (δs, ds) followed by
(f, ω) ↦ δω − df. `GLCProjectiveLineDeRhamGroups` computes its
three groups. The function difference is surjective and the form
difference is injective by the Laurent matching results. Thus every
degree-one cycle lifts, and overlap derivatives add no further
degree-two boundaries.

* `degreeZero` identifies k with the diagonal constants in the kernel.
* `exact_middle` proves exactness in degree one.
* `degreeTwo` identifies the degree-two quotient with k by residue,
  extracting the X⁻¹ coefficient in the dX frame. The generator
  dX/X maps to 1, unchanged by adding any total boundary.

These are Čech–de Rham groups for this cover. A comparison with derived
algebraic de Rham cohomology would require a scheme-level de Rham complex
and a proof that this cover computes its hypercohomology.

### Cartier on the two-term complex of the trivial connection

For a field k of characteristic p > 0, [restrict scalars](GLCProjectiveCartierPush.lean)
along Y ↦ Xᵖ, fixing k. The [affine calculation](GLCProjectiveCartierAffine.lean)
identifies the kernel and cokernel of the resulting k[Y]-linear
differential with free lines. In degree one the coefficient at n is
the old coefficient at p(n+1)−1. Inverse Cartier represents f(Y) dY
by f(Xᵖ) X^(p−1) dX. Ordinary differential pullback would kill dY.

In the [Laurent frame](GLCProjectiveCartierLaurent.lean) dX/X the
operator multiplies mode m by m. The [chain homotopy](GLCProjectiveCartierSplit.lean)
divides by m outside pℤ and vanishes on pℤ. This contracts the p−1
nonzero residue classes of modes. [Inversion](GLCProjectiveCartierModes.lean)
negates this primitive in the reversed coordinate. With frames dX and
−dY the overlap factor is X⁻². On [actual chart and overlap sections](GLCProjectiveCartierSections.lean)
the inclusions, projections and homotopy commute with the corresponding
Čech differences. Over F₃ the tests distinguish the exact X dX from
the nonzero class of dX/X, which Cartier fixes with residue one.

The [kernel and cokernel cones](GLCProjectiveCartierSheaf.lean) are
universal for the associated module sheaves on the two charts and
the overlap. For a ring map φ from R to S with R a principal ideal
ring, the [numerator map](GLCProjectiveCartierDirect.lean) from the
tilde of S as an R-module to the scheme direct image of the free line
is an [isomorphism on every open](GLCProjectiveCartierDirectIso.lean).
The proof [clears denominators](GLCProjectiveCartierClear.lean) on basic
opens and works for the Laurent ring too. [Transport the universal
cones](GLCProjectiveCartierDirectCones.lean) along this isomorphism.
The [operator comparison](GLCProjectiveCartierDirectOp.lean) identifies
the transported differential on every open with the operator computed
on upstairs germs, for [both signed charts and the log frame](GLCProjectiveCartierDirectPower.lean).

On the glued line, take the [pullback of the chart direct images](GLCProjectiveCartierDirectGlue.lean)
over the common Laurent direct image. The [edge morphisms](GLCProjectiveCartierDirectEdge.lean)
are specified by their action on numerators. In each chart functions
restrict by the chart ring map, and [signed forms](GLCProjectiveCartierDirectData.lean)
first acquire a factor of the local coordinate to pass to the dX/X frame.
The [restriction squares](GLCProjectiveCartierDirectMap.lean) induce
maps on these pullback sheaves. Both [chain homotopy identities](GLCProjectiveCartierDirectSplit.lean)
and the [kernel and cokernel universal properties](GLCProjectiveCartierDirectResidue.lean)
hold in module sheaves on the model. Over F₃ the direct-image map sends
the pole to the unit numerator and takes −Y² dY to overlap coefficient X⁻¹.

The [scheme endomorphism](GLCProjectiveCartierGlobalPower.lean) glues
X ↦ Xᵖ and Y ↦ Yᵖ while fixing coefficients. The [source differential](GLCProjectiveCartierGlobalSections.lean)
is defined on matching sections of the ordinary tilde sheaves on every open.
Its components in the dX and −dY frames are the localized chart derivatives.
The [overlap calculation](GLCProjectiveCartierGlobalDerivative.lean) checks
their agreement in the dX/X frame, including on local fractions.

The [ordinary direct image comparison](GLCProjectiveCartierGlobalGlue.lean)
identifies both pushed terms with the pullbacks of the affine direct
images. It respects both chart projections and uses the Laurent square
on the overlap. [pushD_app](GLCProjectiveCartierGlobalMap.lean) identifies
the linear differential on every open with the source differential on
its inverse image. The [transported splitting](GLCProjectiveCartierGlobalSplit.lean)
gives both chain homotopy identities and the kernel and cokernel universal
properties for this ordinary direct image. The result concerns the signed
two-chart model only. Derived direct image and comparison with a general
smooth-scheme de Rham complex remain outside this calculation.

### Rank of the coefficient-preserving power map

For every p > 0, [the chart and overlap squares](GLCProjectiveCartierFreeCover.lean)
are cartesian. The preimage of each target chart is the same chart,
since the power map preserves D(X) and D(Y) under inverse image.
The [monomial bases](GLCProjectiveCartierFreeBasis.lean) for restriction
of scalars on the polynomial and Laurent rings both have rank p.
They give [finiteness and flatness](GLCProjectiveCartierFreeFinite.lean)
of the scheme morphism by locality on this target cover.

[chartFree and overlapFree](GLCProjectiveCartierFreeSheaf.lean) identify
the ordinary direct image of the structure sheaf on these opens with
the associated modules of functions on Fin p. These exhibit local
freeness directly. The pin has no bundled finite locally free scheme
morphism predicate with prescribed rank. The [two restriction routes](GLCProjectiveCartierFreeTransition.lean)
agree on the common Laurent open. The zero chart uses Xⁱ and the infinity
chart uses Yⁱ = X⁻ⁱ. Both keep 1 fixed. For 0 < i < p the latter gives
X^(p−i) times the inverse **target** coordinate, acting upstairs by X⁻ᵖ.
Only the differential frame uses the sign in −dY. No assumption on
the characteristic or perfection of the field is needed here.

### Splitting of the ordinary direct image of 𝒪

For every positive exponent p the [scheme-module isomorphism
`PowerSum.splitting`](GLCProjectiveCartierSummandSum.lean) identifies the
ordinary direct image of 𝒪 with the finite biproduct indexed by Fin p.
Index 0 contributes 𝒪(0), and each of the p−1 other indices contributes
𝒪(−1). These are the [original twist equalizers](GLCProjectiveLineEqualizer.lean).
In the convention f(X) = X^z g(X⁻¹), the infinity generator for mode i > 0
is Y^(p−i) = X⁻ᵖ Xⁱ. Thus its scalar in the target chart is the inverse
coordinate. [Reindexing](GLCProjectiveCartierSummandBasis.lean) fixes
the constant generator.

The [mode inclusions and projections](GLCProjectiveCartierSummandMaps.lean)
respect the Laurent restriction maps. Their composites are orthogonal
and [sum to the identity](GLCProjectiveCartierSummandTotal.lean) on the
glued sheaf. The proof compares this sheaf to the [actual pushforward](GLCProjectiveCartierSummandPush.lean)
on the target cover and transports both [twist boundaries](GLCProjectiveCartierSummandTwist.lean)
along the isomorphism of the two overlap schemes. On [global sections](GLCProjectiveCartierSummandSections.lean),
the weight-zero projection is an additive equivalence with inverse
given by its inclusion. This calculation uses only ordinary module sheaves
on the two-chart model.

### Signed forms and the matrix of the differential

For the same power map with p > 0, [FormSum.splitting](GLCProjectiveCartierFormSumSplit.lean)
identifies the ordinary pushforward of the signed form sheaf with
𝒪(−2) ⊕ 𝒪(−1)^(p−1). The summands are the twist equalizers on the
two-chart model. [signedLine](GLCProjectiveCartierFormSumLine.lean)
changes the overlap frame from dX/X to dX by multiplying coefficients
by X⁻¹. The resulting isomorphism with 𝒪(−2) gives `twistSplitting`
on its actual pushforward.

In the [form bases](GLCProjectiveCartierFormSumBasis.lean) the zero mode
has generators X^(p−1) dX and Y^(p−1) (−dY). In the common dX/X frame
their coefficients are Xᵖ and X⁻ᵖ, giving transition X^(−2p).
For 0 < i < p the coefficients are Xⁱ and X^(i−p), giving transition
X⁻ᵖ. These have degrees −2 and −1 in the target coordinate Xᵖ.
The shared [mode maps](GLCProjectiveCartierSummandMaps.lean) turn these
computations into inclusions and projections of sheaves.

In characteristic p, [derivative_basis](GLCProjectiveCartierFormSumDerivative.lean)
gives the same coefficient i on each chart since −(p−i) = i in k.
[FormSum.differential_matrix](GLCProjectiveCartierFormSumMatrix.lean)
identifies the previously constructed `Global.pushD` with the biproduct
map whose first entry 𝒪(0) → 𝒪(−2) is zero and whose other entries
act by i on 𝒪(−1). The theorem `twist_matrix` expresses the same
identity on the structure and twist direct images. The [first positive
entry](GLCProjectiveCartierFormSumComponent.lean) is nonzero on the
zero chart. These are ordinary sheaf maps on the specified model.

### Čech total of the ordinary pushed differential

Over a field of positive characteristic p,
[Pushed.pushedTotal](GLCProjectiveCartierTotalContraction.lean) evaluates
the ordinary direct images and `Global.pushD` on the two actual chart
opens and their intersection. With zero-chart restriction minus
infinity-chart restriction as δ, the arrows are
s ↦ (δs, ds) and (f, ω) ↦ δω − df.

The two biproduct splittings and `FormSum.differential_matrix` give
a [partial inverse](GLCProjectiveCartierTotalInverse.lean) h. It is
zero on the resonant form mode and multiplies mode i > 0 by the
representative of i⁻¹ in ℤ/p. The remaining vertical map is zero
from 𝒪(0) to 𝒪(−2). The [chain maps](GLCProjectiveCartierTotalComplex.lean)
include and project those rows. The homotopy sends (f, ω) to hω and
η to (−hη, 0). The identities `contract₀`, `contract₁`, `contract₂`
prove that dH + Hd is the identity
minus the projection followed by inclusion. The [mode test](GLCProjectiveCartierTotalModes.lean)
checks the minus sign on each nonzero mode.

[The twist rows](GLCProjectiveCartierTotalTwists.lean) identify the
remaining differences with `Cech.sectionDifference`. This yields
constants in degree zero, exactness in the middle and residue in
degree two, normalized to one on the lift of dX/X in the surviving row.
Independently, [Pushed.comparison](GLCProjectiveCartierTotalComparison.lean)
is a k-linear isomorphism of short complexes to `DeRham.total`.
It uses the [fixed inverse-image opens](GLCProjectiveCartierTotalPower.lean),
the signed derivatives in dX and −dY, and surjectivity of the function
difference to check the derivative on all overlap sections.

### Acyclic replacement of the ordinary pushed complex

For this characteristic-p model, `Cartier.Augmentation.pushed` uses the
underlying abelian sheaves of the two ordinary direct images, with
`Global.pushD` in degrees 0 and 1. On a space covered by U and V, write
F[U](W) = F(W ∩ U). The [two-open row](GLCProjectiveAugmentRow.lean) is

```
0 → F → F[U] ⊕ F[V] → F[U ∩ V] → 0.
```

[Unique gluing and local lifts](GLCProjectiveAugmentExact.lean) prove
exactness for any abelian sheaf. The map induced by the differential
between the two rows gives an [augmented bicomplex](GLCProjectiveAugmentBicomplex.lean).
The inner index starts at 0 for the augmentation. Dropping this column
and starting the chart index at 0 gives the explicit
[signed total](GLCProjectiveAugmentTotal.lean) in degrees 0, 1 and 2.
Its middle term lists overlap functions before chart forms.

The [augmentation](GLCProjectiveAugmentResolution.lean) sends a function
to its two restrictions and a form to the pair (0, restrictions).
Writing A and B for the overlap sheaves and v for their differential,
the quotient complex is A → A ⊕ B → B, with arrows x ↦ (x, vx)
and (x, y) ↦ y − vx. Its [splitting](GLCProjectiveAugmentAcyclic.lean)
makes it acyclic. The homology sequence proves `comparison_quasiIso`,
giving [`derivedIso`](GLCProjectiveAugmentPushed.lean) in the derived
category of abelian sheaves before taking global sections.

Both [pushed terms](GLCProjectiveAugmentCharts.lean) satisfy the
two-open difference criterion inside each chart. This uses preservation
of the chart opens by the power map, the actual trivializations of
twists 0 and −2, and the partial fractions proof above.
`resolved_acyclic` gives vanishing of positive `Sheaf.H` for each
term of the replacement. [Evaluation at the terminal open](GLCProjectiveAugmentGlobal.lean)
gives isomorphisms of ℤ-indexed additive cochain complexes to the
earlier pushed Čech total and to the signed Čech–de Rham model.
The [F₃ check](GLCProjectiveAugmentSign.lean) transports (X, 0) back
to the evaluated replacement, applies its last differential and reads
−1 in the dX frame, distinct from 0 and 1.

### Pointwise RΓ on the signed two-chart model

Let Q denote localization of ℤ-indexed cochain complexes at
quasi-isomorphisms, in each of the categories of abelian sheaves and
abelian groups. At a complex K we use the pointwise left Kan extension
of degreewise Γ followed by Q along the source localization Q. Its
diagram has objects (A, t) for all complexes A and derived arrows
t : Q(A) → Q(K). A chain map A → B must commute with the given arrows
after localization. The diagram sends (A, t) to Q(ΓA). This uses
[Mathlib's pointwise definition](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/CategoryTheory/Functor/KanExtension/Pointwise.lean)
in the standard localization universes.

* [`RGamma.preserves`](GLCProjectiveRGammaPreserves.lean) proves that
  Γ preserves quasi-isomorphisms between bounded-below complexes of
  Γ-acyclic abelian sheaves. The lower bounds may differ.
  [Dimension shifting](GLCProjectiveRGammaShift.lean) on consecutive
  cycles starts below the bound. It gives vanishing of positive
  `Sheaf.H` for each cycle of an exact complex with Γ-acyclic terms.
  The cycle sequences then stay exact on sections. Apply this to the
  [mapping cone](GLCProjectiveRGammaCone.lean), whose terms are split
  extensions and whose formation commutes with additive functors.
* In an abelian category with enough injectives, a complex L strictly
  zero below degree zero admits an explicit quasi-isomorphism L → I
  with I nonnegative and termwise injective. Each
  [step](GLCProjectiveRGammaStage.lean) embeds the cokernel of the
  preceding cone differential into an injective Iⁿ. With cone terms
  Lⁿ ⊕ Iⁿ⁻¹, the resulting differential has components −d and the
  quotient map followed by that embedding.
  [Checking the signs](GLCProjectiveRGammaAlign.lean) identifies this
  recursion with the actual mapping cone, including degree −1.
  [`unit_quasi`](GLCProjectiveRGammaReplacement.lean) proves exactness
  of the cone and the required quasi-isomorphism.
* Every map from an arbitrary exact complex into I is
  [null-homotopic](GLCProjectiveRGammaNull.lean). Thus a
  quasi-isomorphism out of I splits in the homotopy category.
  [Calculus of fractions](GLCProjectiveRGammaLocal.lean) gives a chain
  representative, unique up to homotopy, for any derived arrow into Q(I).
  Given a quasi-isomorphism K → I these lifts define a
  [colimit cocone](GLCProjectiveRGammaPointwise.lean) with point Q(ΓI).
  Every competing cocone factors uniquely via its leg at
  (I, Q(I) → Q(K)), using the inverse of Q(K) → Q(I).
* For a quasi-isomorphism K → L with L nonnegative and termwise
  Γ-acyclic, [`computeUniversal`](GLCProjectiveRGammaCompute.lean)
  transports the colimit to Q(ΓL). Its leg over the identity is the
  image of the given map. The proof uses the actual injective
  replacement of L and the preceding preservation theorem.

On the characteristic-p projective-line model K is the ordinary
pushed two-term complex and L is the checked Čech replacement.
[`signedColimit`](GLCProjectiveRGammaProjective.lean) gives the
pointwise RΓ value as the image of the signed Čech–de Rham complex in
the derived category of abelian groups. `signed_unit` identifies the
unit with the augmentation on sections followed by the signed chain
comparison. `canonical_unit` verifies compatibility with every other
colimit of this diagram. The F₃ tests check the universal comparison
and the constant coefficient 2 of the boundary of (X, 0).

Here the input is the ordinary pushed complex. The pointwise theorem
allows unbounded A in its diagram and constructs values for inputs with
the specified nonnegative replacements. It leaves the construction of
a total right-derived functor on all unbounded inputs open.

### From the source de Rham complex to its power-map image

Fix a field k of characteristic p > 0. Let f be the coefficient-preserving
power map of the glued two-chart line. All derived comparisons here are on
underlying abelian sheaves. The charts use the signed infinity frame.

* [Original.differential](GLCProjectiveSourceForms.lean) is the additive
  derivative on the source sheaves. On each target open W, its value on
  f⁻¹W agrees with the ordinary pushed differential by `Global.pushD_app`.
  The source augmentation uses the actual inverse images of the two chart
  opens. Its terms are Γ-acyclic by the two-open lifting criterion applied
  to the original twist 0 and signed twist −2, using the verified equalities
  of the inverse images with the charts.
* [Original.compare_square](GLCProjectiveSourceSquare.lean) compares the
  two augmentations by chain isomorphisms on abelian sheaves. For any
  continuous map the open cuts agree by inverse image of intersections.
  The two biproduct comparisons preserve the alternating difference and
  the negative overlap differential. On taking sections, f⁻¹⊤ = ⊤ gives
  [Original.chain_square](GLCProjectiveSourceCompare.lean).
* [Original.homeo](GLCProjectiveSourceSpace.lean) proves f is a
  homeomorphism of underlying spaces. On each polynomial chart expansion
  is injective and every qᵖ lies in its image by applying Frobenius to the
  coefficients of q before expansion. The spectrum criterion
  [PrimeSpectrum.isHomeomorph_comap](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/RingTheory/Spectrum/Prime/Homeomorph.lean)
  applies even over imperfect k. Chart coverage and the preimage
  equalities give the assertion on the whole line. Consequently direct
  image of abelian sheaves is an [equivalence](GLCProjectiveSourcePush.lean)
  and preserves quasi-isomorphisms. This argument uses more than finiteness.
* [Original.directColimit](GLCProjectiveSourcePoint.lean) computes
  pointwise Rf_* at the source complex by the ordinary pushed complex.
  `direct_unit` is the localized chain isomorphism. Independently,
  `sourceColimit` computes pointwise RΓ by the source Čech resolution.
  `bridge` identifies its value with pointwise RΓ of the ordinary pushed
  complex, and `bridge_unit` proves the square with the two comparison
  maps commutes. Over F₃ the source resolution sends the overlap X with
  zero chart forms to −dX, with coefficient 2.

These are pointwise calculations. They require no identification of f
with absolute Frobenius or with a scheme isomorphism. They do not construct
a total derived functor on all unbounded complexes or assert such exactness
for arbitrary finite morphisms.

### Relative Frobenius and residue on the split line

Write Z for the glued line, S for Spec k, b for the structure map and
φ for a field endomorphism. The pinned scheme library has pullbacks but
no dedicated relative Frobenius interface. The calculation uses the
actual scheme pullback Z ×_{S,Spec φ} S.

* On k[X], apply φ to coefficients and keep X fixed.
  [Polynomial evaluation](GLCProjectiveRelativeChart.lean) exhibits the
  ring pushout, so the affine square is cartesian. The Laurent map fixes
  X and X⁻¹ and commutes with both restrictions. This gives a
  [glued coefficient map](GLCProjectiveRelativeGlue.lean) c : Z → Z
  over Spec φ, with the original two charts as inverse images.
* [Relative.base_change](GLCProjectiveRelativeTwist.lean) proves that
  (c, b) identifies Z with the pullback. Its proof checks the comparison
  isomorphism on the pulled-back open cover by
  [pasting the chart squares](GLCProjectiveRelativeCover.lean).
* For characteristic p > 0 take φ(a) = aᵖ. Glue absolute Frobenius
  by its polynomial chart maps q ↦ qᵖ. The relative map is the unique
  lift of absolute Frobenius and b into the twist.
  [Relative.split_relative](GLCProjectiveRelativePower.lean) identifies
  it with `Global.power`, which sends X to Xᵖ and fixes coefficients.
  The regression over the imperfect field 𝔽₃(T) distinguishes these
  scheme maps using T³ ≠ T.
* The [Kähler pullbacks](GLCProjectiveRelativeForms.lean) vanish on
  both affine charts and the Laurent intersection. The ordinary map
  [Relative.pullChain](GLCProjectiveRelativeResidue.lean) uses the
  substitution on functions and these vanishing maps on forms, with
  the signed total differential δω − df. Its degree-two map is zero.
  The Cartier inverse from the twist −2 Čech quotient to the degree-two
  quotient uses the overlap map in the dX/X frame. It respects the
  chart differences and agrees on the quotient with the canonical
  identification given by `DeRham.range_dOne`. In particular the
  two images of dX/X have residues 0 and 1 respectively.
* [Relative.onSections](GLCProjectiveRelativeCompare.lean) transports
  the ordinary chain map along the two checked section isomorphisms
  for the pointwise RΓ representatives. This calculation is on those
  chain models. It does not assert naturality of a derived functor on
  arbitrary schemes.

### Rigidification at zero and the shifted coefficient test

Over a characteristic-zero field k, use the [signed Čech–de Rham
complex](GLCProjectiveLineDeRham.lean) on the given two charts. The
linear identities below work over any field.

* [Rigid.full](GLCProjectiveRigidModel.lean) retracts the complex onto
  k in degrees 0 and 2, using evaluation at X = 0 and residue. The
  inclusion uses diagonal constants and dX/X. The [normalized
  lifts](GLCProjectiveRigidSplit.lean) invert the function difference
  with zero value at the origin and the form difference after removing
  the residue. For the signed differential δω − df, the homotopy sends
  (f, ω) to the function lift of f and η to (0, form lift of η).
  [The three identities and side conditions](GLCProjectiveRigidContract.lean)
  give id − inclusion ∘ projection = dh + hd, h² = 0, projection ∘ h = 0
  and h ∘ inclusion = 0.
* [Evaluation splits](GLCProjectiveRigidKernel.lean). Its strict kernel
  K [retracts](GLCProjectiveRigidBased.lean) onto the residue line in
  degree 2. A square-zero coefficient line in degree m contributes a
  shift [−m]. Including the tangent shift [1], the [linear test](GLCProjectiveRigidShift.lean)
  K[1−m] has k in degree 1+m and vanishes in every other degree.
  For m = 0 this gives H⁰ = 0 and H¹ = k. For m = −1 it gives H⁰ = k
  and H¹ = 0. The [actual class](GLCProjectiveRigidWitness.lean) of dX/X
  maps to 1 under this H⁰ identification.
* [Squaring](GLCProjectiveRigidSquare.lean) uses the chart and Laurent
  substitutions of `Cartier.Global.power k 2`. The chart form coefficient
  transforms as 2X f(X²) in each local variable, with the −dY frame at
  infinity. The [chain map](GLCProjectiveRigidPull.lean) preserves the
  augmentation and its [shifted action](GLCProjectiveRigidScale.lean)
  doubles the residue generator, tested over ℚ.

These groups are computed on the specified Čech total complex. A
deformation interpretation for rigidified local systems would require
a separate tangent-complex comparison with this based model.

### Pointwise derived sections of the ordinary signed complex

[RegularDR.original](GLCProjectiveZeroResolution.lean) is the two-term
complex of underlying abelian sheaves on the split two-chart line. The
construction works in characteristic zero and in fact over any field.
It uses no Frobenius morphism or choice of prime.

* The functions and forms are the glued regular modules in the
  existing presentations of twists 0 and −2. In the frames dX and −dY
  the Kähler derivatives are the two signed polynomial derivatives.
  The overlap uses dX/X, with −dY/Y = dX/X. At each prime the
  [quotient rule](GLCProjectiveZeroFraction.lean) differentiates b/s
  as (s db − b ds)/s². For [first-order operators](GLCProjectiveZeroOrder.lean),
  knowledge of the overlap square on sx and s²x determines it on x
  when s is invertible. This [numerator test](GLCProjectiveZeroCovariance.lean)
  proves [compatibility](GLCProjectiveZeroChart.lean) on arbitrary opens.
  The [glued derivative](GLCProjectiveZeroGlued.lean) respects restriction.
* The exact two-open rows give a quasi-isomorphic replacement in degrees
  0 through 2. The twist lifting results on each chart also apply below
  their intersection, so all three terms are Γ-acyclic. The
  [section isomorphism](GLCProjectiveZeroSigned.lean) reads the second
  differential as δω − df. [RegularDR.signedColimit](GLCProjectiveZeroPoint.lean)
  computes the pointwise right-derived value on the original complex,
  represented by the signed Čech complex after forgetting k-scalars.
  Its canonical comparison leg is the localization of the augmentation
  on sections followed by that isomorphism.
* [Transporting the contraction](GLCProjectiveZeroTransport.lean) gives
  [cohomology](GLCProjectiveZeroGroups.lean) k in degrees 0 and 2 as
  additive groups and zero elsewhere. The [unit](GLCProjectiveZeroUnit.lean)
  reads a global function at the origin of the zero chart. The
  [class of dX/X](GLCProjectiveZeroClasses.lean) has residue 1 in the
  pointwise object, with a nonzero regression over ℚ.

This computation concerns the specified complex on this model. It
provides neither a general unbounded derived functor nor a comparison
with the tangent complex of a moduli stack.

### Infinitesimal rank-one deformations on the two charts

For the trivial line with its trivial connection, take frames related
by e₀ = (1 + εu)e∞. Over a field k, the [dual-number equations](GLCProjectiveDeformFrames.lean)
give the [linear maps](GLCProjectiveDeformGauge.lean) in degrees −1, 0, 1

    g ↦ (dg, δg)                  (α, u) ↦ δα − du.

Here α is a pair of connection perturbations in the dX and −dY frames.
The two differences have twists 0 and −2 respectively. The gauges include
constants. [Exactness](GLCProjectiveDeformExact.lean) identifies all
stabilizers with constants and every horizontal ordinary variation with
a change of frame. The remaining equation has obstruction given by residue.

The [chain isomorphism](GLCProjectiveDeformWindow.lean) to the signed
Čech complex shifted by [1] is the identity at both ends and sends
(α, u) to (−u, −α). In particular u = X alone has defect −dX.
[Forgetting scalars](GLCProjectiveDeformShift.lean) and localizing gives
the [comparison](GLCProjectiveDeformPoint.lean) with the shift of the
pointwise right-derived value above.

The [cochain tensor product](GLCProjectiveDeformTensor.lean) allows an
arbitrary coefficient complex I in the first factor, viewed as the
underlying complex of a square-zero ideal. Only the linear part is used.
For a [line in degree m](GLCProjectiveDeformProbe.lean), the shift is
[1−m]. [Lifting cycles](GLCProjectiveDeformCycles.lean) identifies
the [classes](GLCProjectiveDeformClasses.lean) of the diagonal gauge 1
in degree m−1 and dX/X in degree m+1. At m = 0, H⁰ vanishes. At m = −1,
H⁰ is detected by residue and the constant gauge lies in degree −2.

This is the linearized two-chart model at the specified connection.
Identifying the tangent of a derived moduli stack and computing stack
cohomology are separate questions.

### Signed cup product on the two-chart representative

[The product](GLCProjectiveCupProduct.lean) uses the ordered charts
(0, ∞). Write L and R for restriction of functions from these charts
and L₁ and R₁ for restriction of forms in the signed frames dX and
−dY. In the dX frame on the intersection, R₁ includes the factor X⁻².
For a cochain (a, (f, ω), η), a and ω are chart pairs, f is an overlap
function and η an overlap form. Its product with (b, (g, ν), θ) has
components

* ab in degree 0,
* (L(a)g + fR(b), aν + ωb) in degree 1,
* L(a)θ + ηR(b) + fR₁(ν) − L₁(ω)g in degree 2.

The minus sign comes from moving a form past one Čech degree. [Exterior products](GLCProjectiveCupWedge.lean)
of two one-forms vanish in the chart and Laurent Kähler modules. The
mixed term agrees with the two Kähler pullbacks. The [bilinear operation on
the actual cochains](GLCProjectiveCupCochains.lean) preserves total
grading, is associative and unital, and satisfies the Leibniz identity
for arbitrary sums, with the parity operator negating degree 1.
Evaluation at X = 0 is multiplicative. In the [sign test](GLCProjectiveCupSign.lean)
take a = (X, 0) and g = X⁻¹ on the overlap. Then Da ∪ g = −dX/X,
a ∪ Dg = dX/X, and g ∪ Da = 0. This product depends on chart order.

[The inclusion](GLCProjectiveCupModes.lean) sends (a, b) to the diagonal
constant a and b dX/X. It preserves products and evaluation at zero.
Its components form the previously checked quasi-isomorphism.
[An explicit primitive](GLCProjectiveCupCycles.lean) compares products
of cycles with products of their chosen representatives. On the
[quotient by boundaries](GLCProjectiveCupQuotient.lean) the resulting
algebra is k[ε]/(ε²) with ε = [dX/X] of degree 2. The
[additive comparison](GLCProjectiveCupCompare.lean) identifies ε with
the pointwise residue generator. The multiplication is proved on this
representative. No multiplicative derived functor is constructed.

### First-order lines with connection on the two charts

Work over k[ε]/(ε²), relative to this coefficient ring. The ideal is
the ordinary copy εk in degree zero. First choose bases on both affine
charts lifting the fixed trivialization of the special fibre. In
[the raw data](GLCProjectiveInfRaw.lean) an overlap unit reduces to 1
and the regular chart forms reduce to zero. [Dual-number arithmetic](GLCProjectiveInfDual.lean)
parametrizes these uniquely by 1 + εf and εA. The connection acts by
s ↦ ds + εAs on all dual-number sections, differentiating the two
coefficients separately. [Restriction](GLCProjectiveInfRestrict.lean)
commutes with this operator in the signed frames dX and −dY.

The transition sends a zero-chart coefficient to the infinity chart.
[Intertwining](GLCProjectiveInfChart.lean) says exactly
A₀(X) − X⁻²A∞(X⁻¹) = df/dX, the equation dOne(f,A) = 0.
For an arrow x → y, the [two gauge equations](GLCProjectiveInfGauge.lean)
on 1 + εa give dZero(a) = x − y. [Linearization](GLCProjectiveInfCompare.lean)
is an equivalence of groupoids retaining the gauge parameter. The
normalized primitive gives an arrow with a₀(0) = 0 between any two
objects. Every other arrow differs by a unique diagonal constant.

[Evaluation](GLCProjectiveInfClassify.lean) therefore identifies the
unframed groupoid with the one-object groupoid of (k,+). The
[framed category](GLCProjectiveInfFrame.lean) allows any lift of the
frame at zero and is equivalent to a point. In the [mixed test](GLCProjectiveInfMixed.lean)
the based gauge (X,Y) sends the object with f = X − X⁻¹ and A = (1,−1)
to the trivial one. The signed overlap derivative is 1 + X⁻².

### Removing the affine basis choices

Let A → R be a surjective ring map with square-zero kernel I, and M
a projective A-module with a specified basis of M/IM over R.
[The lifting argument](GLCProjectiveLiftBasis.lean) assumes that this
reduced basis has one element. Every lift of it spans M because I² = 0.
Splitting the resulting surjection A → M by projectivity proves
injectivity, since the splitting sends the lift to a unit reducing to 1.
The [choices](GLCProjectiveLiftUnits.lean) form a torsor under 1 + I.
For dual numbers the parameter is exactly the old ε coefficient.

[The module groupoid](GLCProjectiveLiftMaps.lean) fixes reduced
coordinates on projective modules over the dual numbers of the product
k[X] × k[Y] and the Laurent overlap k[X,X⁻¹]. Its [objects](GLCProjectiveLiftAtlas.lean)
include both semilinear restrictions, their specified reductions and
compatible Leibniz operators reducing to the ordinary derivatives.
There are no supplied lifted bases. In any lifted basis the restrictions
give Laurent bases, with −dY = X⁻² dX. Changing lifts gives
[natural isomorphisms](GLCProjectiveLiftPresent.lean) of the comparison
functors satisfying the composition law. [Every gauge](GLCProjectiveLiftFull.lean)
lifts uniquely, giving an [equivalence](GLCProjectiveLiftEquivalence.lean)
with the unframed chart groupoid.

A [frame at zero](GLCProjectiveLiftPoint.lean) specifies an evaluation
functional over the dual-number origin reducing to ordinary evaluation.
Normalizing by a constant gauge gives the [framed equivalence](GLCProjectiveLiftFramed.lean)
and contractibility. In the [rational regression](GLCProjectiveLiftExample.lean)
the lift 1 + ε(X,Y) of the trivial basis fixes the origin and recovers
the mixed transition and signed forms above.

This removes the chart basis hypothesis for these module data.

### Effective first-order lines on the dual-number charts

The [thickened scheme](GLCProjectiveEffectiveSpace.lean) glues two copies
of Spec k[ε]/(ε²)[X] along the [Laurent open](GLCProjectiveEffectiveOpen.lean)
by inversion fixing ε. For the presented geometric data, write t = 1 + εf.
The [matching-pair sheaf](GLCProjectiveEffectivePairs.lean) is the pullback
of the two maps from the chart direct images to the overlap direct image.
Its sections on every open are pairs with matching images. In the infinity
line frame the [two maps](GLCProjectiveEffectiveFormula.lean) carry weights
(t, 1) for the line and (t, X⁻²) for its forms, since −dY = X⁻² dX.
The [chart isomorphisms](GLCProjectiveEffectiveRecover.lean) recover both
free associated modules and their prescribed overlap identifications.

The coordinate derivatives kill the dual-number constants. Adding the
chart potentials gives [compatible operators](GLCProjectiveEffectiveCovariance.lean)
on arbitrary opens. The [glued connection](GLCProjectiveEffectiveGlobal.lean)
is a morphism of abelian sheaves with the Leibniz rule checked after both
jointly injective projections. [Gauges](GLCProjectiveEffectiveHorizontal.lean)
act functorially on the line and intertwine the connections. Evaluation
on the unit [recovers the presented data](GLCProjectiveEffectiveRead.lean)
in the specified frames. In the [mixed example](GLCProjectiveEffectiveExample.lean)
with t = 1 + ε(X − X⁻¹), the two frame sections 1 − εX and 1 − εY
both restrict to 1 − εX⁻¹ in the common frame.

### Relative Kähler forms on the thickened charts

Write K = k[ε]/(ε²). For the polynomial and Laurent k-algebras R, use
the two-component ring R[ε]/(ε²) with its [K-algebra structure](GLCProjectiveDualBase.lean).
The [frame comparison](GLCProjectiveDualLift.lean) computes Mathlib's
relative Kähler module over K on both components. For the [signed
frames](GLCProjectiveDualFrames.lean) dX and −dY it recovers the
coefficientwise ELine derivatives. In particular dε = 0 and
d(εX) = ε dX ≠ 0, also checked over ℚ. The [inversion pullback](GLCProjectiveDualPull.lean)
gives d(X⁻¹) = −X⁻² dX. Hence −dY contributes X⁻² dX in the common frame.

The two [associated-module restrictions](GLCProjectiveDualBoundary.lean)
act on every numerator by Kähler pullback times the line transition on
that side. Their [matching-pair sheaf](GLCProjectiveDualGlue.lean) is
isomorphic to the signed form target. The [transported connection](GLCProjectiveDualGlobal.lean)
recovers the chart operators and commutes with both overlap restrictions
on arbitrary opens. On [regular numerators](GLCProjectiveDualOperator.lean)
it gives ds + sα for the specified potential α.

### Universal relative derivation on the thickened line

For the trivial ELine with zero potentials, the [two unit numerators](GLCProjectiveKUnivUnit.lean)
match. Applying the connection to a function times this section
defines a [relative sheaf derivation](GLCProjectiveKUnivGlobal.lean)
into the glued Kähler module. Its [chart projections](GLCProjectiveKUnivNumerator.lean)
send each numerator a to the actual Kähler differential da.

For any module sheaf N on this scheme, [relative derivations](GLCProjectiveKUnivRelative.lean)
are additive on each open, commute with restriction, satisfy Leibniz
and kill the images of K on subopens of both charts. Every such
derivation factors uniquely through the glued differential by a
scheme-module morphism. No presentation or quasi-coherence of N is
required. Each [chart open is principal](GLCProjectiveKUnivFraction.lean).
The [affine Kähler lift](GLCProjectiveKUnivLift.lean) gives the formula
on numerators. Clearing denominators gives the [local factors](GLCProjectiveKUnivLocal.lean)
on arbitrary chart subopens. Since the coordinate differential freely
generates there, the factors [glue uniquely](GLCProjectiveKUnivGlue.lean)
even when successive opens use different charts.

Over ℚ the [factorization to the signed form sheaf](GLCProjectiveKUnivExample.lean)
detects ε dX on the zero chart. This universal property is specific to the
two-chart model and the indicated K-actions. It supplies no general
scheme differentials API or derived tangent comparison.

### Recovering the projective chart modules

On the dual-number projective line a locally free rank-one module sheaf
with a single trivialization on the reduced projective line supplies
both [projective chart presentations](GLCProjectiveAFrameGlobal.lean).
Their modules are the sections on the affine charts. Each inferred
frame agrees as a sheaf map on the special fibre with the appropriate
restriction of the given trivialization. The
[proof and scope](RANK-ONE-REDUCED-FRAMES.md) use square-zero corrections
and partial fractions on the affine line.

### Intrinsic relative connections on the framed thickening

The [framed reconstruction](RANK-ONE-PRESENTED-COMPARISON.md) now has
an [intrinsic version](GLCProjectiveKLineRealize.lean). On each chart
subopen the [Leibniz symbol](GLCProjectiveKLineSymbol.lean) pairs the
signed scalar differential with a line section. Its coefficient uses
the signed frame at infinity. These pairings [glue](GLCProjectiveKLineTensor.lean)
and represent the sheaf tensor product against arbitrary module sheaves.
Changing the scalar frame identifies the pairing with one for the
universal relative differential. [Transport](GLCProjectiveKLineTransport.lean)
in either direction preserves the horizontal equation. The form map in
that equation is [forced](GLCProjectiveKLineMaps.lean) by the line map.

The [frame-free reconstruction](GLCProjectiveInferRealize.lean) takes a
locally free line on this thickening, a trivialization on the special
fibre, and an additive operator satisfying the intrinsic connection law
with its tensor target. It infers the two signed operators and the
horizontal overlap transition. [Reduction](GLCProjectiveInferHorizontal.lean)
gives the ordinary signed derivative on every chart subopen. The
[proof and gauge test](RANK-ONE-REDUCED-FRAMES.md) explain why choices
of lifts can give different Laurent transitions.

[Horizontal trivializations](GLCProjectiveRigidLineClassify.lean) of
this actual connection to the structure module with its universal
relative differential exist for each prescribed reduction. They form
a torsor under 1 + εk. A compatible choice of frame at the thickened
origin determines both sheaf isomorphisms uniquely. The
[origin square and proof](RANK-ONE-REDUCED-FRAMES.md) concern ordinary
dual numbers.

### Cubic thickening with given chart frames

Take R = k[ε]/(ε³) with its [split augmentation](GLCProjectiveCubicBase.lean).
On the [glued scheme](GLCProjectiveCubicSpace.lean) over R we use
e∞ = t e₀, with t reducing to 1, and regular potentials in the frames
dX and −dY. Their overlap equality is `NilGauge.Compatible` in the
dlog X frame. The [additive sheaf operator](GLCProjectiveCubicOperator.lean)
satisfies the chart Leibniz rule on every open. The chart derivations
differentiate only the polynomial variable.

[Cubic.cubic](GLCProjectiveCubicExample.lean) gives a horizontal
isomorphism to the unit-transition, zero-potential presentation.
The line and signed form maps use identical chart multipliers u, v
with t = u⁻¹v on the overlap. Both maps pull back to the identity
in the given reduced chart frames. Fixing u(0) = 1 makes this pair
unique. [All automorphisms of the glued line](GLCProjectiveCubicAutomorphisms.lean)
are scalar units. The reduction-preserving ones are 1 + (ε),
act horizontally with the same scalar on forms, and compose by
[multiplication in R](GLCProjectiveCubicClassify.lean).

Over ℚ the [mixed example](GLCProjectiveCubicMixed.lean) uses
u(X) = 1 + εX and v(Y) = 1 + εY. The zero-chart potential is
ε − ε²X, whose linear term survives, and the infinity-chart potential
has the opposite sign in its own variable. The hypotheses supply
the chart presentation and compatible regular potentials.

### Relative differentials of the cubic two-chart scheme

The [signed forms sheaf](GLCProjectiveCotangentUniversal.lean)
with unit line transition represents derivations relative to R.
Here a [relative derivation](GLCProjectiveCotangentRelative.lean)
is an additive operation on every open, compatible with restrictions,
satisfying Leibniz and killing the images of the cubic base on each
chart subopen. Its target may be any module sheaf on this scheme.
Reduction preserves the chart topology. This gives
[fractions](GLCProjectiveCotangentFraction.lean) over the thickened
rings, so the polynomial Kähler universal maps uniquely extend and
[glue](GLCProjectiveCotangentFactor.lean). In the
[Laurent frame](GLCProjectiveCotangentLaurent.lean) dlog X, the two
chart frames dX and −dY have coefficients X and X⁻¹.

The original signed operator for each presented line satisfies Leibniz
for the [sheaf tensor product](GLCProjectiveCotangentTensor.lean)
with this representing object. Any intertwining square forces its
target map to be the [induced tensor map](GLCProjectiveCotangentMaps.lean).
The [rational test](GLCProjectiveCotangentExample.lean) checks the
mixed gauge and detects d(ε²X) = ε² dX ≠ 0 while dε = 0.

### Recovering a line with trivial reduction on the cubic model

[CFrame.recover](GLCProjectiveCFrameRecovery.lean) starts with an actual
module sheaf locally isomorphic to the structure sheaf around each point,
a chosen global trivialization of its pullback along the
[special-fibre inclusion](GLCProjectiveCFrameFiber.lean), and a relative
connection in the tensor sense above. It returns a horizontal isomorphism
to the unit-transition line with zero potentials. Both induced chart maps
pull back to the restrictions of the chosen trivialization.

On each affine chart the reduced unit lifts by [gluing](GLCProjectiveCFrameGlue.lean)
local lifts. The [second correction](GLCProjectiveCFrameSplit.lean)
includes the cross term from the first. The common reduction makes
the [Laurent transition](GLCProjectiveCFrameReduction.lean) equal to 1
modulo ε. Its factorization t = u⁻¹v with u(0) = 1
[preserves the reduction](GLCProjectiveCFrameNormalized.lean).
[Global relative one-forms vanish](GLCProjectiveCFrameVanish.lean),
so Leibniz forces the horizontal comparison. The [signed potentials](GLCProjectiveCFramePresent.lean)
also recover the connection in the lifted frames. Over ℚ the inverse
of 1 + εX requires [ε²X²](GLCProjectiveCFrameExample.lean). This argument
concerns this specific thickening and a trivialized special fibre.

### Lifting a prescribed reduced trivialization

Let φ : R → S be a surjection of commutative rings with nilpotent kernel.
For a Laurent unit t over R, suppose the reduced transition is already
trivialized by polynomial units a and b over S. In the convention e∞ = t e₀
this means φ(t) = a(X)⁻¹ b(X⁻¹). The [framed lift](GLCProjectiveNilFramesLift.lean)
gives unique polynomial units u, v reducing to a, b with
t = u(X)⁻¹ v(X⁻¹), once a lift of a(0) to a unit of R is fixed.
[Unit lifting](GLCProjectiveNilFramesUnits.lean) supplies such a value.
The discrepancy for arbitrary preliminary lifts reduces to 1, so the
finite ideal-power induction below applies. When φ(t) = 1 the normalized
identity reduction only needs nilpotence of the kernel.

For the signed two-chart line over a coefficient algebra R over a field k,
[NilFrames.lift_reduced](GLCProjectiveNilFramesHorizontal.lean) takes an
actual module-sheaf isomorphism from the reduced presentation to the unit
line. It [extracts its two multipliers](GLCProjectiveNilFramesRead.lean)
and returns unique compatible regular potentials and a horizontal
trivialization upstairs. Both the line map and the signed target map
[restrict on the two affine charts](GLCProjectiveNilFramesPull.lean) to
the prescribed map and its form map. Fixing the lifted origin value
makes the pair unique among maps with the same chart multipliers on the
line and the target. The proof works in particular in characteristic zero.
It assumes the two-chart presentation upstairs. Recovering one from an
arbitrary locally free sheaf with intrinsic relative connection over a
general nilpotent thickening remains open.

Over ℚ[ε]/(ε⁴), take t = (1 + εX)(1 + εX⁻¹). Every normalized
[trivialization](GLCProjectiveNilFramesQuartic.lean) has coefficient
−ε³ ≠ 0 at X³ in u. The [sheaf test](GLCProjectiveNilFramesExample.lean)
also retains a nonconstant infinity multiplier modulo ε².

### Nilpotent Laurent transitions and the regular connection obstruction

Let I be a nilpotent ideal of any commutative ring R. For a Laurent
polynomial t with all coefficients of t − 1 in I, the
[factorization](GLCProjectiveNilFactor.lean) is

    t = a(X) b(X⁻¹) c,     a(0) = b(0) = 1.

Here a and b are polynomial units, c is a unit of R, and all three
reduce to 1 modulo I. The [coefficient filtration](GLCProjectiveNilOrder.lean)
controls products by convolution. At order d ≥ 1 the additive chart
split gives two [corrections](GLCProjectiveNilStep.lean) whose product
error lies in I^(d+1). This terminates by finite induction without
dividing coefficients. [Uniqueness](GLCProjectiveNilUnique.lean) follows
by matching the ratios on the two charts. Over [ℤ/27](GLCProjectiveNilQuadratic.lean)
the transition 1 + 3(X + X⁻¹) forces a = b = 1 + 3X and c = 1 − 9.

For e∞ = t e₀ the infinity-minus-zero difference of the regular chart
forms must equal the [relative logarithmic derivative](GLCProjectiveNilDerivative.lean)
of t. The proof checks the operators on all Laurent coefficients in
the dlog X frame. For Xⁿ times any such perturbation, the
[obstruction](GLCProjectiveNilObstruction.lean) is exactly n in R.
Over ℤ/9 this excludes degree 3, while degree 9 admits zero chart forms.
These statements concern Laurent algebra and presented chart operators.

### Integral two-chart complex and coefficient change

For any commutative ring R the [chart model](GLCProjectiveWeightCharts.lean)
uses pairs of polynomials in X and Y, with Y = X⁻¹ on the Laurent
overlap. Use dX and −dY on the charts and dlog X on the overlap.
In this section the Čech difference is infinity minus zero. Over a
field the [comparison on sections](GLCProjectiveWeightField.lean)
negates both overlap terms relative to the earlier convention. It
preserves the differential and the contraction and sends the earlier
oriented pole of coefficient c to the pole of coefficient −c.

At nonzero weight n, let s = −1 for n > 0 and s = 1 for n < 0.
Only one chart contributes. The [block equations](GLCProjectiveWeightBlock.lean)
are f ↦ (sf,nf) and (g,a) ↦ sa − ng. The homotopies send (g,a) to sg
and b to (0,sb). At weight zero the infinity constant lifts the
overlap function. The remaining terms are diagonal constants in
degree zero and the dlog X residue in degree two. The explicit
[Laurent lifts](GLCProjectiveWeightLift.lean) divide by no coefficient.
They give a [homotopy equivalence](GLCProjectiveWeightWindow.lean)
of ℤ-indexed complexes of R-modules.

The termwise [semilinear maps](GLCProjectiveWeightBase.lean) for any
ring homomorphism commute with [both differentials and homotopies](GLCProjectiveWeightNatural.lean).
The [ordered cup product](GLCProjectiveWeightProduct.lean) and the
inclusion of the two surviving modes also commute with coefficient
change. The [additive projection](GLCProjectiveWeightModes.lean) fails
to preserve products on cochains over every nontrivial ring. The
zero-chart function X projects to zero, but its product with the
overlap form X⁻¹ dlog X has residue one.

The ordinary [cube pullback](GLCProjectiveWeightCube.lean) multiplies
the [top quotient](GLCProjectiveWeightAction.lean) by three. Under
[non-flat reduction modulo three](GLCProjectiveWeightModThree.lean)
the generator retains residue one and its pullback vanishes. Weight
three still contracts when the vertical derivative vanishes. These
are calculations on the polynomial and Laurent cochains. No inverse
Cartier or geometric derived base-change comparison is asserted.

### Matrix coefficients and the strict evaluation kernel

[Matrix multiplication](GLCProjectiveMatProduct.lean) sums the
ordered scalar cups over the intermediate index. Use all 2 × 2
matrices over a field k. For cochains of degrees m and n the
[bracket](GLCProjectiveMatBracket.lean) subtracts the reversed product
with sign (−1)^(mn). The [graded Jacobi and differential identities](GLCProjectiveMatJacobi.lean)
use the same signs. The multiplicative inclusion from matrices over
k[u]/(u²), with u represented by dX/X in degree two, acts entrywise.

[Evaluation at X = 0](GLCProjectiveMatSplit.lean) splits by constant
matrices. Its strict kernel is preserved by the [contracting homotopy](GLCProjectiveMatContract.lean).
On [cycles modulo boundaries](GLCProjectiveMatCohomology.lean) the
full comparison reads the scalar classes entrywise. The framed
comparison retains only degree-two residue matrices. Based degree-zero
cochains still exist, but every closed one is zero. Constant GL₂ acts
externally by [conjugation](GLCProjectiveMatConjugate.lean). Over ℚ,
for H = diag(1,−1), E = e₁₂ and F = e₂₁, the [tests](GLCProjectiveMatExamples.lean)
give [H,uE] = 2uE, [uE,uF] = 0 and diag(2,1) carrying uE to 2uE.

The [trace obstruction](GLCProjectiveMatTrace.lean) occurs on cochains.
Take a = (X,0) and b = X⁻¹ dlog X on the overlap. The two products
a ⋆ b and b ⋆ a have residues 1 and 0. Thus Ha and Hb are traceless
but the trace of their bracket has residue 2 over ℚ. This rules out
restricting this ordered bracket to the strict traceless subspace.
The calculation concerns this explicit complex only and makes no
identification with the tangent complex of a moduli stack.

### Logarithmic class of a twist

`GLCProjectiveLineLogClass` evaluates the actual infinity-to-zero
transition on the generator to obtain g = X^z, so e∞ = g e₀.
The representative is g⁻¹ dg = z dX/X. The degree-two residue
of `twistClass k z` is z mapped into k, including in positive
characteristic. The sign uses the specified direction of transition.

On the free overlap modules, `tensor_transition` shows that
multiplication identifies the tensor of the two transition maps with
the map for the sum twist. Leibniz gives additivity of representatives
and classes. Replacing e₀ and e∞ by a e₀ and b e∞ for polynomial
units changes g to a⁻¹ b g after restriction. With δ defined as zero
minus infinity, `frame_boundary` computes the correction as
−δ(a⁻¹ da, b⁻¹ db). Thus `class_reframed` proves frame independence.
The audit checks twist −3, a negated infinity frame, and the sum
of twists 2 and −3 over ℚ.

This calculation uses the two-chart Čech–de Rham quotient and the
tensor product on the overlap. Comparison with a derived Chern class
and a global sheaf tensor-product isomorphism remain separate questions.

### Regular connections on the two-chart twist

`GLCProjectiveLineConnection` uses ∇s = ds + sω on each free chart
line, with ω a polynomial Kähler form. The Leibniz rule determines
every such operator from its value at 1. `restrict_nabla` compares
its extension to the Laurent ring with actual chart restriction.

For g = X^z from infinity to zero, `Compatible` requires
∇₀(gs) = g∇∞(s) for every Laurent section s. Equivalently,
g⁻¹ dg = ω∞ − ω₀ after pullback. Since δ takes zero minus infinity,
`compatible_iff_boundary` identifies the logarithmic representative
with δ(−ω₀, −ω∞). Its degree-two class vanishes and hence z = 0 in k.
Conversely the representative itself vanishes in that case and the
two zero forms give compatible derivatives. Injectivity of the form
difference gives uniqueness in the chosen frames.

Thus the criterion is degree zero in characteristic zero and p ∣ z
in characteristic p. Via matching, `onGlobal` sends actual global
sections of twist z to those of twist z − 2. The audit excludes
degree −3 over ℚ and degree 2 over 𝔽₃. In degree 3 over 𝔽₃ it checks
(X, Y²) ↦ (1, Y) in the signed differential frames.

This concerns regular operators on the two charts and their overlap.
A general sheaf of connections and a comparison to a scheme-level
cotangent sheaf are outside this construction.

### Horizontal sections of the regular twist connection

`GLCProjectiveLineHorizontal` computes the kernel of `Connection.onGlobal`.
The output is a matching pair, so it vanishes exactly when its first
polynomial vanishes. In the fixed frames this tests the derivative
of the input polynomial on the zero chart.

Over a field k of characteristic p > 0 and for p ∣ n, n ≥ 0,
`Horizontal.polynomialEquiv` identifies this kernel with polynomials
of degree at most n / p over k. The map sends f to the section with
zero-chart polynomial f(X^p). Its inverse reads the coefficients at
multiples of p. This uses Mathlib's `Polynomial.expand` and
`Polynomial.expand_contract`, leaving coefficients fixed and
requiring no perfectness hypothesis.

The dimension is n / p + 1. In `basis_pair` the j-th basis section
has coordinates (X^(pj), Y^(n−pj)). For any compatible connection,
negative twists have no nonzero horizontal section and in degree
zero all sections are horizontal constants. The audit checks the
nonzero section (X³, Y³) in degree 6 over 𝔽₃, where the kernel has
dimension 3. This computation is specific to the two-chart model
and makes no general Cartier descent claim.

### Power maps of the glued scheme

`GLCProjectiveLinePower` glues the chart substitutions X ↦ X^p and
Y ↦ Y^p to an endomorphism `Power.powerMap` over Spec k. The construction
works for any natural exponent p. In characteristic p it fixes the
coefficients, as required for a k-map. Absolute Frobenius also raises
a coefficient a to a^p, which can differ from a. No perfectness
assumption is used.

`GLCProjectiveLinePowerTwist` and `GLCProjectiveLinePowerComparison`
compare the pullback of the twist n with the twist pn on both charts
and their intersection. The comparison uses the sheaf pullback
functor and composition isomorphisms for the commuting projection
squares. `transition_square` proves that the restricted affine
comparisons intertwine the actual infinity-to-zero transitions.
Indeed, X^n pulls back to X^(pn) for every signed n.
`intersection_independent` shows that both overlap frames yield
the same isomorphism.

In characteristic p > 0 and degree n ≥ 0,
`GLCProjectiveLinePowerSections` identifies global sections of twist n
with the horizontal kernel for twist pn. `horizontal_pair` computes
both coordinates by the chart maps on functions. Over 𝔽₃ the audit
checks (X, Y) ↦ (X³, Y³) from twist 2 to twist 6 and X⁻² ↦ X⁻⁶
on an overlap numerator with negative transition.

The scheme endomorphism is global. The module-sheaf isomorphisms
are on the charts and intersection. Assembling them into one
isomorphism in the global module category remains open. No general
Cartier descent comparison is used.

The following geometric steps remain open.

* Construct derived de Rham local systems for the dual torus on the curve.
  Identify their singularity stack with triples consisting of a bundle,
  connection and horizontal coadjoint section
  ([Corollary 10.4.7](https://arxiv.org/pdf/1201.6343v4#page=97)).
  Realize the geometric torsor on the relevant site, identify its
  associated coadjoint bundle with the sheaf above, and construct the
  induced connection and its horizontal sections. Extending the
  single-point test beyond these two examples requires a
  horizontality and connectedness argument on the curve.
* Construct singular support and identify the zero-support subcategory of
  IndCoh with the image of QCoh
  ([Corollary 8.2.8](https://arxiv.org/pdf/1201.6343v4#page=78)).
  This supplies the target identification in §1.5.4.
* For §1.5.3 one also needs the two bundle stacks, the Weil-pairing
  Poincaré line bundle, and the enhanced Fourier–Mukai transform from
  D-modules on `Bun_T` to QCoh on dual local systems. The coarse functor
  first applies inversion, then the enhanced transform. Only the effect
  of inversion on tangent coordinates is checked here.

## Reuse decision

The [revision-pinned reuse ledger](REUSE.md#foundation-reconciliation-2026-12-12)
distinguishes upstream APIs we tested on this pin from external candidates.
No dependency or toolchain upgrade is required for the former.

1. **Build the higher comparison on Mathlib.** Keep its Hom differential,
   ordinary localization, good truncation and Dold–Kan.
   [Simplicial mapping modules](GLCMappingSimplicial.lean) now apply that
   composite to the linear Hom bifunctor. Normalization recovers its good
   truncation naturally in both arguments. The [bounded field test](GLCMappingSimplicialTests.lean)
   carries the degree −1 witness into normalized H₁.
   [Chain-level composition](GLCMappingChainsComp.lean) takes the total
   tensor of two good-truncated Hom complexes to the good truncation
   of the composite Hom complex. Write M(E,F) for the chains of maps
   from E to F. The map M(F,G) ⊗ M(E,F) → M(E,G) sends g ⊗ f to g ∘ f.
   For g of chain degree p the boundary of the composite is
   dg ∘ f + (−1)ᵖ g ∘ df. In degree zero the Leibniz rule gives the
   required lift to cycles, and a degree-zero factor contributes no
   outgoing differential. The normalization isomorphisms transport this
   product to the total tensor of normalized Moore chains. The audit
   takes the (1,1) boundary for a map from the rational identity disk
   followed by the degree −1 witness. The signed term evaluates to −1.
   [Alexander–Whitney cuts](GLCAlexanderWhitney.lean) use Mathlib’s
   `SimplexCategory.subinterval` to split [n] into [0,p] and [p,n].
   For p + q = n, `alternating_faces` compares the alternating sum over
   all faces of [n+1] with the two boundary sums from the adjacent cuts.
   It holds for any weight on pairs of simplex maps valued in an abelian
   group. The back boundary has the extra sign (−1)ᵖ, so the two terms
   deleting the shared vertex cancel. The tetrahedron test computes
   front and back sums of 3 and −2.
   [Normalized tensor components](GLCAlexanderWhitneyTensor.lean) give
   linear maps `N_n(X ⊗ Y) → N_p(X) ⊗ N_q(Y)` for p + q = n, natural in both
   simplicial modules over a commutative ring. The source uses the
   pointwise tensor product. A shared degeneracy repeats a vertex in
   at least one of the two intervals. Projecting the factors kills that
   term, and Mathlib’s decomposition of the complementary projection
   gives factorization through the normalized source. In bidegree (1,1),
   projecting s₁x ⊗ s₀y and then cutting recovers x ⊗ y for normalized
   edges. The audit uses rational edges 2 and 3 and obtains 6 under
   multiplication.
   [Tensor differential compatibility](GLCAlexanderWhitneyDifferential.lean)
   holds componentwise. For p + q = n, taking the boundary in degree n + 1
   and then cutting at p gives the sum of the front differential on the
   (p + 1,q) cut and (−1)ᵖ times the back differential on the (p,q + 1)
   cut. The proof starts with the alternating face complexes, projects
   both targets and restricts the source to normalized Moore chains.
   The audit uses the identity differential from degree 1 to degree 0
   over ℚ. On the mixed tensor of 2 and 3 the front term vanishes and the
   (1,0) component evaluates to −6.
   [The Alexander–Whitney chain map](GLCAlexanderWhitneyTotal.lean)
   assembles these components in Mathlib’s `HomologicalComplex.tensorObj`.
   In degree n it sums over `i : Fin (n + 1)`, sending each cut to the
   summand of bidegree (i,n − i). In positive degrees both differentials
   each give a sum over the cuts of degree n − 1 after dropping a zero
   endpoint term. Projection onto any summand recovers the corresponding
   normalized cut, and the chain map is natural in both simplicial modules.
   The audit recovers −6 after applying the total tensor differential
   to the assembled map.
   [Associativity](GLCAlexanderWhitneyAssociativity.lean) holds for these
   chain maps. For p + q + r = n, the two orders of cutting select the
   intervals [0,p], [p,p + q] and [p + q,n]. Factorization removes the
   intermediate projection onto normalized chains. Mathlib’s associator
   on complexes sends each nested summand to its other parenthesization.
   Reindexing the two finite sums gives equality after applying the
   pointwise and total tensor associators. The audit projects an iterated
   map in degree 3 to (1,1,1), recovers 2 ⊗ (3 ⊗ 5) over ℚ and obtains
   30 under multiplication.
   [Both unit laws](GLCAlexanderWhitneyUnit.lean) hold for the same
   normalized chain map. The constant simplicial tensor unit normalizes
   to the ground ring in degree zero because all its positive-degree
   simplices are degenerate. Mathlib’s left and right tensor unitors
   read off the (0,n) and (n,0) coordinates. With the unit identification,
   the two composites agree with normalization of the corresponding
   pointwise unitors. The audit tensors a rational normalized edge of
   value 3 with the constant simplex 2 on each side and obtains 6 both ways.
   [Oplax monoidal normalization](GLCAlexanderWhitneyOplax.lean) packages
   these maps and laws as Mathlib’s `Functor.OplaxMonoidal` instance on
   `normalizedMooreComplex (ModuleCat R)` for a commutative ring R.
   Use `open scoped GLCFoundations.AlexanderWhitney` to enable the instances.
   The counit η sends N(𝟙) isomorphically to 𝟙. The cotensorator δ sends
   N(X ⊗ Y) to N(X) ⊗ N(Y) by the Alexander–Whitney chain map. The audit
   projects δ in degree 2 to (1,1) and recovers 6 in the rational test.
   [Lax monoidal inverse Dold–Kan](GLCAlexanderWhitneyGamma.lean)
   uses Mathlib’s `Adjunction.rightAdjointLaxMonoidal` for N ⊣ Γ.
   Its tensorator Γ K ⊗ Γ L → Γ(K ⊗ L) is adjoint to the Alexander–Whitney
   chain map followed by the two Dold–Kan counits. The same scope enables
   this instance. For K and L given by good truncations of linear Hom
   complexes, the tensorator is natural in both pairs of complexes.
   After normalization and the target counit, each coordinate recovers
   the corresponding cut followed by the two normalization comparisons.
   The audit uses two copies of the mapping module from ℚ in degree 0
   to ℚ in degree −1. The (1,1) coordinate on a mixed two-simplex
   recovers 2 ⊗ 3, which evaluates to 6.
   [Simplicial composition](GLCMappingSimplicialComp.lean) follows the
   tensorator by Γ of the chain product. For complexes in a linear
   category over a field, this gives a morphism of simplicial modules
   Map(F,G) ⊗ Map(E,F) → Map(E,G). For each split p + q = n,
   take the front p-simplex of the later map and the back q-simplex of
   the earlier map. Project each to its normalized cochain and compose.
   The sum of these products is the top normalized cochain of the
   composite. On vertices this gives ordinary chain-map composition
   under `vertexHomEquiv`. For the identity chain map, the constant
   simplices contribute only the endpoint cut. The two resulting unit
   laws hold as equalities of simplicial morphisms. For ℚ in consecutive
   degrees 0, −1 and −2, the audit composes two oppositely degenerate
   edges. Only the (1,1) cut survives, and the degree −2 cochain sends
   the generator to 1.
   [Associativity and enrichment](GLCMappingSimplicialAssoc.lean) compare
   the two chain products on every triple of degrees using the tensor
   associator and cochain associativity. Naturality and associativity
   of the lax tensorator then give the associativity diagram for the
   simplicial morphisms. For complexes in a linear category over a
   field k, `mappingEnrichment` packages the given Hom objects and
   identities as a Mathlib `EnrichedCategory` over simplicial k-modules.
   Mathlib lists the earlier arrow first, so the bundled composition
   swaps the two simplicial factors before applying `simplicialComp`.
   The audit starts with three degree −1 cochains between consecutive
   shifts of ℚ. It composes their degenerate three-simplices, changes
   the bracketing and evaluates the (1,2) and (1,1) cuts. The resulting
   degree −3 cochain sends the generator to 1.
   [The Moore calculation](GLCMappingMoore.lean) describes classes using
   the actual simplicial faces. Vertices agree in H₀ exactly when an
   edge joins them. Edges based at zero agree in H₁ exactly when they
   are faces 0 and 1 of a triangle with face 2 zero. The field example
   realizes the original witness by a based edge with no such triangle
   to zero. [The degree-zero comparison](GLCMappingHZero.lean) identifies
   vertices with chain maps and normalized H₀ with morphisms in Mathlib's
   homotopy category. The comparison takes a vertex class to its chain
   map modulo chain homotopy and commutes with precomposition and
   postcomposition by chain maps. The regression detects the identity
   class of ℚ in degree zero by its action on cohomology.
   [Kan fillers](GLCMappingKan.lean) prove Mathlib’s `SSet.KanComplex`
   for the underlying simplicial set of every simplicial module over a
   commutative ring. In particular, `mappingModule_kan` applies to the
   inverse Dold–Kan mapping modules over a field. Given a horn missing
   face k, start at zero. For i below k add sᵢ(xᵢ − dᵢy) in increasing
   order, then for i above k add sᵢ₋₁(xᵢ − dᵢy) in decreasing order.
   For each previously matched index j, collapsing the repeated pair
   sends face j into itself. Horn compatibility then makes the
   correction vanish on that face. The Yoneda
   equivalence turns the resulting simplex into a map from Δ[n+1]
   whose restriction equals the given horn map. For the rational mapping
   module from degree 0 to degree −1 the audit fills Λ[2,0] with based
   edges of scalars 1 and 2 on faces 1 and 2. Face 0 has scalar −1.
   [Change of base to simplicial sets](GLCMappingSSet.lean) gives the
   degreewise forgetful functor its lax monoidal structure. The tensor
   comparison sends (x,y) to x ⊗ y and the unit picks 1. Mathlib’s
   `TransportEnrichment` then gives the same mapping spaces with
   cartesian composition. Each is Kan by the horn calculation.
   The chain-map equivalence on vertices respects identities and
   composition, giving `mappingSimplicialCategory` on the ordinary
   category of cochain complexes. The audit applies `sHomComp` to
   oppositely degenerate rational edges scaled by 2 and 3 and reads
   the coefficient 6 on the normalized two-simplex.
   The simplicial set `mappingNerve` is Mathlib’s `SimplicialNerve`
   of this category. For any simplicial category, evaluation at the
   unique object of the thickened point identifies nerve vertices
   with objects. The inverse uses the identity on the constant object.
   Thus the vertices of `mappingNerve` are precisely the complexes.
   [The full inner horn proof](GLCNerveAssembly.lean) shows that
   `mappingNerve` is a quasicategory. The argument below works for every
   locally Kan simplicial category on this Mathlib pin.
   [The normalized H₀ category](GLCMappingHZeroCategory.lean) uses these
   homology modules as its morphisms. Composition is bilinear and takes
   any two vertex representatives to the class of their composite chain
   map. The comparison gives a linear functor and an equivalence with the
   homotopy category. Over ℚ the regression composes the first inclusion
   into a binary sum with each projection and distinguishes the identity
   class from zero.
   [The shifted comparison](GLCMappingHOne.lean) identifies normalized
   Hₙ with chain maps from F to G⟦−n⟧ modulo homotopy, naturally in
   both arguments. In degree one every such class has a based edge
   representative. Two representatives agree exactly when a triangle
   has them as faces 0 and 1 and zero as face 2. In the example over ℚ,
   doubling the source doubles the class of the scalar-one edge, so
   no such triangle connects it to its image.
   [The degree-zero actions](GLCMappingActions.lean) make every Hₙ a
   bifunctor on the ordinary H⁰ category. The bilinear source and target
   actions commute and recover the maps induced on normalized homology
   by actual simplicial maps. Homotopic representatives act identically,
   and nullhomotopic representatives act by zero. The rational regressions
   send a scalar-one edge to scalar six by acting by two and three,
   and exhibit a bounding triangle after postcomposition by the nonzero
   inclusion into the cone of the identity.
   [Graded composition](GLCMappingProduct.lean) gives a bilinear product
   Hₘ(F,G) × Hₙ(E,F) → Hₘ₊ₙ(E,G). It uses the shifted comparison in
   positive degrees and the vertex comparison followed by the inverse
   zero-shift isomorphism in degree zero. The product is associative,
   has the identity vertex classes as units and recovers both actions
   when either degree is zero. The rational regression chooses based
   edges for two successive shifts of ℚ[0] and proves their classes
   have nonzero product in H₂.
   [The graded category](GLCMappingGraded.lean) packages these modules and
   products with their unit and associativity laws. An arrow of degree n
   followed by one of degree m has degree m + n. The ordinary category
   of homogeneous arrows remembers degrees even on zero maps. Its
   degree-zero subcategory is linearly equivalent to the existing H₀
   category by the identity on normalized classes. The comparison sends
   a chain map to its homotopy class and the graded version at zero
   inserts the inverse zero-shift isomorphism.
   [The inner two-horn construction](GLCInnerHorn.lean) uses only Mathlib’s simplicial
   category and simplicial set APIs. For any simplicial category C,
   `CoherentNerve.comparison` maps its ordinary nerve to its homotopy
   coherent nerve. An ordinary diagram assigns the same composite to
   every path with fixed endpoints. Every coherent edge comes from an
   ordinary arrow because the thickened interval has a unique path
   between ordered endpoints. For a map from Λ[2,1], naturality
   identifies the common vertex of the two specified edges. The
   comparison sends the corresponding composable pair to a triangle
   with constant homotopy. Yoneda gives a map from Δ[2], and horn
   extensionality verifies that its restriction is the original map.
   The audit distinguishes the composite path through vertex 1 from
   the direct path in the thickening of {0,1,2}. This construction
   requires no Kan assumption.
   [The homotopy category comparison](GLCMappingHo.lean) proves
   `mappingHoEquivalence` from Mathlib’s `SSet.hoFunctor.obj (mappingNerve k)`
   to the ordinary homotopy category of cochain complexes in a
   k-linear preadditive category. On an edge it takes the corresponding
   chain map to its homotopy class. The inclusion of the direct path
   into the path through vertex 1 of a thickened triangle gives an
   edge from the long side to the composite of the short sides.
   Conversely, `CoherentNerve.withPath` builds a triangle by recording
   when a flag of paths begins to contain vertex 1. Taking the second
   short side to be the identity realizes the Moore edge criterion as
   a relation in the nerve. Every path class admits a single-edge
   representative. The audit checks that on the cone of a rational
   identity map, the distinct identity and zero edges bound such a
   triangle and have the same class.
   [Both inner three-horns](GLCInnerThree.lean) admit fillers in the
   coherent nerve of any locally Kan simplicial category. In particular
   `mappingNerve_innerThree` extends actual maps out of Λ[3,1] and Λ[3,2].
   In the [thickened square](GLCThickSquare.lean) each path from 0 to 3
   records which of vertices 1 and 2 it contains. The two orders of
   adding these vertices divide the square into triangles. The given
   faces fix three sides, two by composition with the adjacent arrows.
   [Two Kan lifts](GLCKanSquare.lean) in the Hom from 0 to 3 supply the
   common diagonal and the missing side. [The tetrahedron](GLCTetrahedron.lean)
   checks enriched composition on the four strictly increasing triples
   and recovers the prescribed triangles on all flags. The audit uses
   the rational identity cone with identity consecutive arrows and zero
   two-step diagonals, applying contraction in opposite directions.
   [The coherent corner](GLCCoherentCorner.lean) handles the extension
   problem in the long Hom in every finite dimension. Paths between
   two vertices of a thickening form a cube on the interior vertices.
   For a missing inner vertex k, `Corner.cover` identifies the union of
   the upper faces and all lower faces except k with the images of
   enriched composition and the retained coface maps. Given compatible
   maps on these faces, `Corner.fill` extends them to the entire long Hom
   whenever their common target is Kan.
   [The flag pairing](GLCCubeFlags.lean) selects a simplex whose
   intersection with the existing domain is an ordinary horn. Each
   [Kan lift](GLCCubeKan.lean) therefore enlarges the domain, and the
   finite number of flag supports suffices for the full cube, including
   every degenerate simplex. The audit distinguishes two missing faces
   of the three-cube in the thickening of [4] and checks that extension
   preserves a based edge of scalar 1 in the rational mapping example.
   [Extraction from an inner horn](GLCNerveExtraction.lean) evaluates
   a flag of paths on an ordinal retraction fixing that flag and
   missing a vertex other than k. Two choices give the same value by
   naturality after retracting onto their common fixed vertices.
   Every proper interval misses an outer vertex, so this determines
   its entire simplicial Hom map.
   [The corner prescriptions](GLCNervePrescriptions.lean) use these
   maps to compose at each internal vertex and read the remaining
   cofaces directly. Splitting a common flag at two internal vertices
   reduces agreement of two composition faces to enriched associativity.
   [Assembly](GLCNerveAssembly.lean) uses `Corner.fill` for the Hom from
   the first object to the last, checks the enriched functor equations
   and recovers each retained face as an equality of enriched functors.
   Thus `simplicialNerve_quasicategory` proves Mathlib’s
   `SSet.Quasicategory` condition in all dimensions. Its specialization
   `mappingNerve_quasicategory` applies to the linear cochain model.
   The audit checks a four-horn in which the missing face of every
   filler contains a triangle with identity short edges and distinct
   zero long edge on a contractible rational complex.
   [Equivalences in the mapping nerve](GLCMappingEdgeEquivalence.lean)
   are detected on the class of an edge in Mathlib’s `SSet.hoFunctor`.
   The pin has no separate edge-equivalence predicate. For the linear
   cochain model, `mappingEdge_triangles_iff` proves that invertibility
   is equivalent to the existence of an inverse edge and two actual
   2-simplices with degenerate long sides. The proof lifts the inverse
   in the chain homotopy category and uses the two homotopies to build
   the triangles. Over a field, `fieldNerveEdge_iff` identifies both
   tests with quasi-isomorphism for every 1-simplex. The regression
   takes the zero endomorphism of a rational complex with nonzero H⁰
   and of its identity cone. Only on the cone is the zero edge its own
   inverse, even though the zero map has no strict chain inverse.
   Identifying simplicial-set homotopy groups and proving the dg
   localization and stable Ind universal properties remain open.
2. **Start automorphic geometry in parallel, with the affine case.**
   Compare the intrinsic operator algebra and principal-open localization
   in AlgebraicAnalysis against the needed local input to D-modules.
   Separately compare StacksCore and Alper's torsor gluing statements against
   effective fpqc descent for the groupoid of torsors on the base-changed
   curve. [The scalar Amitsur test](GLCAmitsur.lean) proves the
   faithfully flat ring equalizer using a tensor contraction and Mathlib
   exactness reflection. The [module version](GLCAmitsurModule.lean)
   proves unique descent of an element of a scalar-extended module
   satisfying both face tests. [The morphism comparison](GLCAmitsurHom.lean)
   identifies the maps between given scalar extensions that descend
   uniquely, by the second-face square. The [equivalence comparison](GLCAmitsurIso.lean)
   reflects bijectivity and checks descent of the inverse without another
   compatibility hypothesis. The [coaction split equalizer](GLCAmitsurCoaction.lean)
   adds an object-level step: the coaction identifies a given module
   with the equalizer of two maps after tensoring, before flatness.
   [Flat reconstruction](GLCAmitsurEffective.lean) then identifies
   the original module with the scalar extension of its invariant
   module, compatibly with the coaction.
   [Commutative algebra recovery](GLCAmitsurAlgebra.lean) uses a supplied
   B-algebra coaction on C satisfying the counit and coassociativity laws
   for a tower A → B → C. Its invariant A-subalgebra I equalizes the
   coaction and the right inclusion. When B is flat over A, the canonical
   map `B ⊗[A] I → C` sending `b ⊗ i` to `algebraMap B C b * i` is a
   B-algebra equivalence intertwining the two coactions.
   [The algebra round trip](GLCAmitsurAlgebraRoundTrip.lean) identifies
   each commutative A-algebra R with the canonical invariants of
   `B ⊗[A] R` via `r ↦ 1 ⊗ r` when B is faithfully flat over A.
   This equivalence is natural in A-algebra maps. Extending it to B
   and then applying recovery gives the identity B-algebra map.
   [The category of multiplicative coactions](GLCAmitsurAlgebraCategory.lean)
   has commutative B-algebras equipped with these coactions as objects
   and coaction-preserving B-algebra homomorphisms as maps. Extension
   and invariants are functors for any A → B. Flatness gives a natural
   recovery isomorphism. Under faithful flatness, the algebra round trip
   supplies the triangle identity for an equivalence with commutative
   A-algebras. This comparison concerns supplied scalar-extension
   coactions only.
   [Affine scheme recovery](GLCAffineSpecRecovery.lean) identifies
   Spec C with the fiber product of Spec B and Spec I over Spec A
   for the supplied coaction under flatness of B over A. Its projections
   are induced by the B-algebra structure and the invariant inclusion.
   The square for coaction-preserving algebra maps commutes in the
   contravariant direction.
   [The recovery square](GLCAffineSpecRecoverySquare.lean) compares
   the transition on the two pullbacks of Spec C with the canonical
   identification for the pullback of Spec I. Pasting the pullback
   squares and using equality of the two maps to Spec A defines this
   identification independently of the coaction. The transition
   preserves the map to Spec I even before imposing flatness.
   [Descent along one derivation](GLCAmitsurConnection.lean) assumes
   compatible k-linear derivations on A and B. The tensor connection
   differentiates both factors, and their sum is balanced over A.
   The connection preserves the invariant equalizer of a horizontal
   coaction. Under flatness, recovery intertwines the extended
   connection with the supplied operator and determines the descended
   operator uniquely. Under faithful flatness the base comparison
   also intertwines the operators. This treats one chosen derivation.
   [Polynomial Weyl modules](GLCPolynomialWeyl.lean) use the associative
   algebra generated by X and D with DX − XD = 1. A connection along
   d/dX defines its action, uniquely determined by the given polynomial
   multiplication and connection operator. A polynomial-linear map
   intertwines this action exactly when it is horizontal. Flat Amitsur
   recovery is Weyl-linear for a compatible derivation over the polynomial
   line. The case where the cover itself is the polynomial line is also
   checked. This presentation works in arbitrary characteristic.
   [Ordered Weyl normal forms](GLCPolynomialWeylPBW.lean) give a basis
   of words X^i D^j over every commutative coefficient ring. The relation
   gives spanning. Acting on k[Y][X] by X and ∂/∂X + Y sends each ordered
   word applied to 1 to X^i Y^j, so coefficient extraction gives uniqueness
   without dividing by factorials. Faithfulness here concerns this
   auxiliary representation with the extra variable Y.
   [Order on polynomial operators](GLCPolynomialOrder.lean) is measured
   by iterated commutators with multiplication by arbitrary polynomials.
   Over a commutative ring, the ordinary action on k[X] sends X^i D^j
   to an operator of order at most j. For a characteristic-zero field,
   [the ordinary action](GLCPolynomialOperators.lean) identifies the
   Weyl quotient with the algebra of all finite-order k-linear operators
   on k[X], matching order with the PBW filtration by derivative degree.
   Taking j brackets [T, X], applying the result to 1 and dividing by j!
   recovers the polynomial coefficient of D^j.
   On the [Laurent overlap](GLCLaurentOrder.lean), the extended derivative
   satisfies [∂, X⁻¹] = −X⁻² and order is tested against every Laurent
   multiplier. The single coordinate X suffices to test each order bound.
   Over a characteristic-zero field, [restriction](GLCLaurentOperators.lean)
   is an injective algebra map preserving and reflecting order. Agreement
   on polynomials determines the extension among finite-order operators.
   Each Laurent operator of order at most n has a unique expansion through
   D^n with Laurent polynomial coefficients, recovered by the same brackets.
   [Laurent inversion](GLCLaurentInversion.lean) acts by involutive
   conjugation preserving each operator order. With Y = X⁻¹ it sends
   ∂Y to −X²∂X and ∂Y² to X⁴∂X² + 2X³∂X. On the
   [two charts](GLCProjectiveLineOperators.lean), two finite-order
   operators match exactly when a unique finite-order Laurent operator
   intertwines both polynomial pullbacks along the scheme projections.
   This checks compatibility on this overlap only.

   **Spencer test on the two charts.** Over a characteristic-zero field
   let R be k[X] or k[X,X⁻¹], with D its actual finite-order operator ring.
   [Normal forms](GLCSpencerNormal.lean) and [right division](GLCSpencerDivision.lean)
   give a [short exact sequence of left D-modules](GLCSpencerResolution.lean)

       0 → D → D → R → 0,     F ↦ F∂,     G ↦ G(1).

   The [quotient equivalence](GLCSpencerFree.lean) respects the left action.
   The derivative coefficients shift by one under right multiplication,
   and the two arrows commute with polynomial restriction.

   Adjoin a central square-zero coefficient ε of degree −1. The
   [three terms](GLCSpencerThick.lean) have generators εe₁ in degree −2,
   (e₁, εe₀) in degree −1 and e₀ in degree 0, with d(εe₁) = −ε∂e₀.
   [Strict changes](GLCSpencerChange.lean) reducing to the identity
   have one off-diagonal entry. [Rescaling](GLCSpencerRescale.lean)
   e₁ by −X² for the [infinity chart](GLCSpencerCoordinates.lean)
   transports this entry by left multiplication by −X⁻².

   On the Laurent overlap the [automorphism](GLCSpencerOverlap.lean)
   1+b with b(e₁) = εX⁻¹e₀ and b(e₀) = 0 has inverse 1−b.
   The [coefficient of X⁻¹](GLCSpencerTrace.lean) after evaluation at 1
   is one. It vanishes on all chart differences and on both left and
   right multiples of ∂. Conversely, zero residue suffices to express
   an entry as a chart difference modulo operators J∂.

   For the trivial line and a coefficient line in degree −1, the
   [local Hom differential](GLCSpencerHomLocal.lean) is positive
   precomposition by right multiplication by ∂. The [two terms](GLCSpencerHomComponents.lean)
   exhaust the cochains. The [infinity restriction](GLCSpencerHomRestrict.lean)
   on maps out of e₁ uses the inverse Spencer change of frame −X⁻².
   [Evaluation](GLCSpencerHomRead.lean) identifies it with the
   [section difference](GLCSpencerHomSquare.lean) in the frame −dY.
   The resulting [Čech total](GLCSpencerHomTotal.lean) has degrees −1, 0, 1.
   Its deformation shift [1] is [chain-isomorphic](GLCSpencerHomProbe.lean)
   to the linearized two-chart complex with the degree −1 coefficient line.
   Projecting 1+b to its εe₀ component on e₁ and augmenting gives
   [the same degree-zero class](GLCSpencerHomClass.lean) as dX/X,
   with residue +1. This compares the displayed strict complexes.

   For the trivial rank-two connection, [tensoring with k²](GLCSpencerTwoTensor.lean)
   preserves both [exact Spencer sequences](GLCSpencerTwoResolution.lean).
   The [entries](GLCSpencerTwoEntries.lean) of the operator-linear maps
   give the full two-by-two matrix of [Hom differentials](GLCSpencerTwoMaps.lean).
   The [restriction maps](GLCSpencerTwoRestrictions.lean) account for
   the infinity generator. A [constant basis change](GLCSpencerTwoBasis.lean)
   acts by conjugation. The [signed total](GLCSpencerTwoTotal.lean)
   identifies the shifted degrees −2, −1, 0 with matrix Čech–de Rham
   degrees 0, 1, 2.
   The [square-zero automorphism](GLCSpencerTwoShear.lean) with
   [overlap correction](GLCSpencerTwoOverlap.lean) X⁻¹ times a matrix A
   maps to the [logarithmic matrix](GLCSpencerTwoRepresentative.lean)
   A dX/X. The [class](GLCSpencerTwoClass.lean) recovers A as its
   residue. In particular E₁₂ survives despite its zero trace, and
   conjugation by diag(2,1) doubles its residue over ℚ.

   On each chart and its Laurent overlap, the [local lifts](GLCSpencerDgLifts.lean)
   act on the doubled Spencer resolution by [operator matrices](GLCSpencerDgMatrix.lean).
   A function acts diagonally, and a one-form acts with a minus sign from
   the first generator to the zeroth. This sign gives the [Hom differential](GLCSpencerDgCochain.lean).
   [Evaluation](GLCSpencerDgChart.lean) recovers the coefficients. The
   [product](GLCSpencerDgProduct.lean) applies the right factor first
   and agrees with the [chart projections](GLCSpencerDgProjection.lean)
   of the ordered matrix cup. For characteristic zero,
   [extension of entries](GLCSpencerDgExtension.lean) and
   [conjugation](GLCSpencerDgConjugation.lean) by the
   [Spencer frame change](GLCSpencerDgFrame.lean) give the
   [signed pullback](GLCSpencerDgPull.lean) on these lifts.
   [Naturality](GLCSpencerDgTransport.lean) holds for composition and
   the differential. The [rational test](GLCSpencerDgTest.lean)
   distinguishes the two orders of E₁₂ and E₂₁ dY despite equal traces.
   This compares local cochains in degrees zero and one. A quasi-isomorphism
   to the full endomorphism dg algebra is not asserted.
   General derived descent and a moduli-stack comparison remain open.


   For an arbitrary polynomial g over a characteristic-zero field, the
   [principal localization](GLCPrincipalOrder.lean) uses commutators
   with every localized multiplier. [Bounded operators](GLCPrincipalOperators.lean)
   are spanned by localized coefficients times derivative powers.
   They extend uniquely along polynomial-algebra maps between such rings,
   compatibly with identities and composition. A nonzero target denominator
   gives injectivity and reflection of each order bound.
   [Restriction from k[X]](GLCPrincipalRestriction.lean) agrees with the
   Laurent construction at X. Inverting h on D(g) gives the same operator
   as restricting directly to D(gh) in the iterated localization.
   These results concern principal opens of the affine line.
   For each order bound n, the [n+1 coefficients](GLCPrincipalCoefficients.lean)
   give linear coordinates compatible with restriction. For R = k[X,1/g],
   [principal-cover gluing](GLCPrincipalGluing.lean) identifies the bounded
   operator space on Spec R with the space of families on D(a) agreeing
   on D(ab), for any covering set of generators in R. The proof glues
   coefficients using the structure ring equalizer. Composition is compatible
   with gluing and sends bounds i and j to i+j. This proves the gluing
   condition on the principal basis at each filtration level.
   On Spec k[X], the [order-n sheaf](GLCOperatorSheaf.lean) is the
   structure-module sheaf of n+1 coefficients. Every open is principal
   because k[X] is a principal ideal domain. Over a characteristic-zero
   field, sections on every open identify with the operators of order
   at most n on its function ring. Multiplication by a function acts on
   the output. The filtration maps are module sheaf morphisms and
   k-bilinear composition commutes with restriction, adding order bounds.
   The [localization comparison](GLCOperatorSections.lean) recovers the
   previous operator restrictions on any model of each basic open.
   On the two-chart projective-line model the
   [overlap isomorphism](GLCOperatorOverlap.lean) acts by
   [conjugation](GLCOperatorConjugation.lean) on bounded operators.
   Reading both pullbacks over the same overlap ring makes it linear
   over that ring. It commutes with restriction and composition, with
   order bounds added, and with [pullback of the filtration maps](GLCOperatorPullback.lean).
   In [Laurent coordinates](GLCOperatorLaurent.lean) the squared infinity
   derivative becomes X⁴∂² + 2X³∂. The [fixed-order module sheaf](GLCOperatorGluing.lean)
   is the pullback of the two boundary maps. Its two chart restrictions
   recover the affine module sheaves, with this transition on the overlap.
   The composition comparison here is on the overlap, without a bundled
   global filtered algebra.
   For the [twisted overlap](GLCOperatorHalfDensity.lean), the transition
   f ↦ X^z f(X⁻¹) conjugates the infinity derivative to −X²∂ + zX.
   The coefficient of X⁻¹ in a product is unchanged when the factors
   transform by z and −z−2. This is the residue used on Čech representatives.
   [Formal transpose](GLCLaurentTranspose.lean) exists uniquely at each
   finite order over a characteristic-zero field by integration by parts
   and Laurent normal form. It reverses products and preserves the order
   filtration. A pair of polynomial chart operators matches for twist z
   exactly when their transposes match for −z−2. In particular −1 is
   self-dual. This calculation concerns operators on the Laurent overlap
   and provides the full-intersection comparison for the next construction.

   The [twisted order-n module](GLCOperatorTwisted.lean) on this two-chart
   projective line is glued with inversion followed by
   [conjugation by the frame unit](GLCOperatorGauge.lean). On the full
   intersection this recovers the Laurent action above. Both chart pullbacks
   recover the affine sheaf, and the filtration maps have their given
   restrictions. The [affine transpose](GLCOperatorLocalTranspose.lean)
   sends aⱼ∂ʲ to (−∂)ʲaⱼ and is natural on opens. Its
   [overlap square](GLCOperatorTransposeOverlap.lean) holds on every subopen
   by restriction of the coordinate basis and the right multiplication law.
   On [glued sections](GLCOperatorTransposeSheaf.lean) transpose gives
   additive equivalences for complementary twists. They commute with
   restriction and the filtration maps, reverse chartwise composition,
   and square to the identity at twist −1. These are sectionwise laws
   for the additive sheaves. Transpose exchanges left and right scalar
   multiplication.

   The [filtered union](GLCOperatorUnion.lean) embeds into the product
   of the two chart endomorphism rings. Its identity has order zero and
   composition sends orders at most i and j to order at most i+j. Each
   open is quasi-compact since its two chart preimages are principal.
   A finite subcover therefore gives a common order bound for gluing in
   the [sheaf of rings](GLCOperatorRingSheaf.lean). For the two-chart
   projective line over a characteristic-zero field, [formal transpose](GLCOperatorAntiIso.lean) identifies this sheaf in twist z with the
   opposite sheaf in twist −z−2 and preserves and reflects each order
   bound. In twist −1 this gives an involutive anti-automorphism.

   [Restriction of scalars](GLCOperatorModules.lean) along this
   anti-isomorphism gives an equivalence from sheaves of left modules
   in twist z to sheaves of right modules in twist −z−2. A right module
   means a left module over the opposite sheaf. The underlying abelian
   sheaves and maps are unchanged. Each operator acts on the right by
   its transpose on the left, compatibly with restriction and the
   filtration. At twist −1 the [coordinate derivative](GLCOperatorModuleChart.lean)
   on the zero chart restricts to the corresponding derivative on every
   subopen. Its right action is the negative of its left action, so both
   actions have the same horizontal sections there.
   [Commutators in two directions](GLCAmitsurCommutator.lean) treat
   two compatible pairs of derivations. The mixed terms in the two
   compositions cancel. When the derivations commute on both rings,
   the curvature is linear over the coefficient ring and commutes
   with scalar extension and recovery. Faithful flatness reflects
   vanishing after extension of a base pair. For a supplied coaction
   with two horizontal operators, flatness alone suffices for the
   commutator to vanish exactly when it vanishes on the invariants.
   [Horizontal morphisms and descent](GLCAmitsurHorizontalCategory.lean)
   give an equivalence for faithfully flat scalar extension and two
   specified commuting derivations on each ring, compatible along the
   algebra map. Modules carry commuting connection operators. Upstairs
   the supplied Amitsur coaction must be horizontal in both directions.
   Maps intertwine both operators and preserve the coaction upstairs.
   Restriction to invariants needs no flatness, recovery needs flatness,
   and the unit uses faithful flatness.
   [Tensor products of connections](GLCAmitsurConnectionTensor.lean)
   use the balanced Leibniz sum in each direction. The operators commute
   on the tensor product. For a flat cover, the tensor coaction is
   horizontal and factorwise recovery intertwines the operators. For a
   faithfully flat cover, the canonical binary and scalar comparisons
   on invariants are horizontal in both directions.
   [Horizontal tensor constraints](GLCAmitsurConnectionCoherence.lean)
   lift the ordinary associator, unitors and swap in each direction.
   [Symmetric monoidal descent](GLCAmitsurConnectionMonoidal.lean)
   restricts the equivalence to finite projectives over rings in the
   same universe. Under faithful flatness the invariant functor and
   its specified scalar-extension inverse preserve the symmetry, and
   the two horizontal round trips are monoidal. The connection data
   still consist of the two supplied commuting directions.
   [Dual connections](GLCAmitsurConnectionDual.lean) act on the linear
   dual by differentiating the value and subtracting the functional
   applied to the differentiated input. The two operators commute,
   and both dual recovery and the comparison on invariants intertwine
   them. [Horizontal duality](GLCAmitsurConnectionDuality.lean) checks
   the evaluation and coevaluation descent squares and the two triangle
   identities as Mathlib exact pairings downstairs and upstairs.
   The [round-trip comparison](GLCAmitsurRoundTrip.lean)
   recovers a specified base module under faithful flatness and checks
   naturality on coaction-preserving maps. The [affine overlap transition](GLCAmitsurOverlap.lean)
   is involutive and exchanges the two scalar actions on the overlap.
   The [triple-overlap check](GLCAmitsurTriple.lean) proves diagonal
   compatibility and the braid on the full triple tensor, by tracking
   all three scalar actions. The [converse](GLCAmitsurOverlapConverse.lean)
   recovers the coaction by inserting the unit and proves the two
   constructions inverse on a fixed module. The [overlap-ring module](GLCAmitsurOverlapRing.lean)
   identifies the transition as semilinear for the swap on `B ⊗ₐ B`.
   The [affine scheme square](GLCAffineOverlapScheme.lean) identifies
   the overlap with the actual fiber product of spectra. Its two
   projection ring maps give exactly the two scalar actions, and
   the ring swap and multiplication give the geometric exchange
   and diagonal. [Right scalar extension](GLCAffineOverlapModule.lean)
   identifies the extension along the second projection with the
   overlap module, linearly over the overlap ring. [Factor swap](GLCAffineOverlapSwap.lean)
   relates the two actual scalar extensions by a semilinear equivalence
   over the swap of overlap rings. The [linear Čech transition](GLCAffineCechTransition.lean)
   cancels that swap against the coaction's swap, giving a linear
   isomorphism of the actual scalar extensions over the same ring.
   Its unit recovers the coaction and its diagonal formula recovers
   the multiplication action. For a supplied multiplicative coaction,
   [the algebra transition](GLCAffineCechAlgebra.lean) upgrades this
   same map to an isomorphism of overlap algebras without flatness.
   Applying Spec gives an isomorphism from the second pullback of
   Spec C to the first over Spec (B ⊗[A] B). Its coordinate projection
   comes from the coaction followed by insertion into the first slot.
   [The algebra converse](GLCAffineCechAlgebraConverse.lean) recovers
   a multiplicative coaction from an isomorphism of the two overlap
   algebras. It assumes the diagonal identity and the Čech braid in
   tensor coordinates on `B ⊗[A] (B ⊗[A] C)`. Overlap linearity gives
   both scalar identities. Evaluation on `1 ⊗ c` gives the coaction,
   and both constructions are inverse on a fixed algebra C without
   flatness. This criterion starts with algebra maps in the specified
   scalar models.
   [Affine recognition](GLCAffineSpecRecognition.lean) recovers an
   overlap algebra isomorphism from an isomorphism over the overlap
   between the second and first scheme pullbacks of Spec C. The two
   constructions are inverse. Equality of the diagonal sections under
   this isomorphism is equivalent to the tensor counit condition.
   [The three geometric faces](GLCAffineSpecFaces.lean) pull this
   isomorphism back along the actual pair projections. The order on
   schemes is 23 followed by 12, compared with 13.
   [Tensor coordinates](GLCAffineSpecFrames.lean) and the
   [projection equations](GLCAffineSpecRoutes.lean) compare both routes
   on the spectrum of `B ⊗[A] (B ⊗[A] C)`.
   [Triple recognition](GLCAffineSpecBraid.lean) proves that the geometric
   cocycle is equivalent to the tensor braid. With the diagonal equation,
   this gives a multiplicative coaction whose scheme transition is the
   supplied isomorphism. The correspondence uses the specified affine
   pullbacks of Spec C and requires no flatness.
   [Affine effectivity](GLCAffineSpecEffectivity.lean) starts from that
   geometric isomorphism and the diagonal and triple equations. Its
   coordinates define an equalizer A-subalgebra I of C. If B is flat
   over A, the canonical map from Spec C to the fiber product of Spec B
   and Spec I over Spec A is an isomorphism. Its projections come from
   B → C and I ↪ C. Transporting the tautological transition of this
   fiber product recovers the supplied isomorphism from the second
   pullback to the first.
   [Compatible morphisms](GLCAffineSpecMorphisms.lean) are scheme maps
   over Spec B whose two base changes commute with the supplied
   transitions. This square holds exactly when the contravariant map
   on coordinates preserves the coaction. The
   [category of presented affine descent data](GLCAffineSpecDescent.lean)
   uses these maps and the geometric diagonal and cocycle equations.
   Recognition and realization are inverse up to natural isomorphism
   without flatness. Each arrow restricts on coordinates to a map of
   the equalizers, and the geometric recovery is natural under flatness.
   For faithfully flat B over A this category is equivalent to the
   opposite of the category of commutative A-algebras. The inverse
   counit recovers the same fiber product comparison. This statement
   is confined to the specified affine presentations.
   [Finite generation](GLCFiniteDescent.lean) descends along any faithfully
   flat A → B ([Stacks, Tag 03C4 (1)](https://stacks.math.columbia.edu/tag/03C4)).
   A finite generating set of B ⊗[A] M lifts from the scalar extension
   of a finitely generated submodule of M. Faithful flatness reflects
   surjectivity of its inclusion. This requires no pairing on M.
   [Finite presentation](GLCFinitePresentationDescent.lean) also descends
   ([Stacks, Tag 03C4 (2)](https://stacks.math.columbia.edu/tag/03C4)).
   For a finite free surjection onto M, Mathlib's B-linear
   `LinearMap.tensorKerEquiv` identifies the extended relation module
   with the kernel after base change. Descending finite generation of
   this kernel yields a finite presentation over A.
   [Finite projectivity](GLCFiniteProjectiveDescent.lean) descends
   because flatness and finite presentation descend separately and
   together imply projectivity. For a supplied scalar-extension
   coaction on a finite projective B-module P, the recovery isomorphism
   identifies B ⊗[A] inv(P) with P. If B is faithfully flat over A,
   the invariant equalizer is therefore finite projective over A.
   [Constant fiber rank](GLCInvariantRank.lean) descends as well.
   For each prime q of B over p of A, the canonical map κ(p) → κ(q)
   extends the fiber of the invariant module at p to the fiber of P at q
   via recovery. These fiber dimensions agree with Mathlib's
   `Module.rankAtStalk` for finite flat modules. Since every prime of A
   has a lift, constant rank n on the cover is equivalent to constant
   rank n on the invariant module.
   [Module descent](GLCAmitsurModuleCategory.lean) bundles scalar
   extension and invariants into a faithfully flat equivalence between
   A-modules and B-modules with supplied Amitsur coactions. Morphisms
   on the cover are all B-linear maps preserving the coactions.
   [Fixed-rank descent](GLCFixedRankDescent.lean) restricts both
   functors, the unit and the counit to the full subcategories of
   finite projective modules with stalk rank n at every prime.
   A compatible map between extensions descends by restricting to
   invariants and applying the two unit comparisons. This result
   concerns affine module data.
   [Tensor products of coactions](GLCAmitsurTensor.lean) use the
   tensor product over B and multiply the two coefficients of the
   supplied coactions. For a flat algebra, recovering each factor
   separately gives an equivariant isomorphism from the scalar
   extension of the tensor of the invariant modules. For a faithfully
   flat algebra, the invariant comparison sends p ⊗ q to p ⊗ q
   over B. Both comparisons are natural in all compatible linear
   maps. The unit recovers A from the scalar coaction on B. The
   associativity and unit equations hold after including invariants
   into the ambient modules. Finite projective modules of ranks m
   and n give a recovered finite projective module of rank m * n.
   [Dual coactions](GLCAmitsurDual.lean) use faithful flatness and
   finite projectivity of the supplied B-module P. For A and B in
   the same universe, extending the A-linear dual of its invariants
   gives the B-linear dual of P. Compatibility with this comparison
   uniquely determines the dual coaction. Its invariants recover
   the base dual. [Evaluation and coevaluation](GLCAmitsurDuality.lean)
   are maps of coactions and descend to the ordinary maps over A.
   Both triangle identities hold by tensor contraction, with
   coevaluation independent of the chosen finite dual family.
   [Tensor symmetry](GLCAmitsurSymmetry.lean) is the B-linear
   factor swap. It intertwines the two coaction formulas by
   commutativity of the coefficients. The swap is natural for
   compatible maps and commutes with recovery and the comparison
   on invariant submodules.
   [Symmetric monoidal invariants](GLCAmitsurMonoidal.lean) use
   the full subcategories of finite projectives of all ranks.
   With faithful flatness and rings in one universe, Mathlib checks
   that the invariant functor is a strong braided functor between
   symmetric monoidal categories and an equivalence of categories.
   Its comparison maps are the tensor and scalar comparisons above.
   On the cover the tensor, associator, unitors and braiding have
   the ordinary underlying B-linear maps.
   [Evaluation pairings](GLCAffinePairing.lean)
   extend across the actual tensor and unit comparisons. Compatible
   pairings of two specified base modules descend, and faithful flatness
   reflects invertibility. [Coevaluation contraction](GLCAffineFiniteProjective.lean)
   factors through a finite free module; an identity contraction makes
   its target finite projective. [Faithfully flat reflection](GLCFaithfulContraction.lean)
   commutes contraction with base change and identifies the inverse
   image of 1 in a compatible perfect pairing. The identity contraction
   upstairs gives finite projectivity downstairs. The [rank-one chart calculation](GLCRankOneContraction.lean)
   proves the identity on a free rank-one scalar extension from the
   chart and pairing, without assuming it. [Rank-one fibers](GLCRankOneFiber.lean)
   extends the descended perfect pairing to each field-valued point,
   including actual prime residue fields. Each factor has dimension
   one there. [Principal-open charts](GLCRankOneOpen.lean) use a finite
   pure-tensor presentation of the inverse image of 1 to cover all primes
   and trivialize the specified base module after each localization.
   [Inverse rank-one coactions](GLCRankOneInvariantPairing.lean)
   produce the required compatible multiplication pairing on their
   recovered extensions and hence a chart cover of the invariant
   module. [Affine unit Čech cocycles](GLCRankOneUnitCocycle.lean)
   construct these coactions from a normalized unit on the actual overlap
   ring, using the three triple-overlap ring maps. The inverse cocycle
   gives the paired coaction and thus a principal-open chart cover over
   a faithfully flat base. The converse recovers the normalized cocycle from
   the coaction and derives invertibility by collapsing the first and
   third positions of the triple overlap. The two constructions are inverse
   on the fixed free module. [Frame changes](GLCRankOneFrameChange.lean)
   send invariant sections to invariant sections by multiplication by a
   compatible scalar. When it is a unit the map is an isomorphism, and
   after scalar extension it agrees with multiplication in the chosen
   coordinates. [Unit changes of frame](GLCRankOneGauge.lean) construct the
   new cocycle by multiplying by the coboundary; identity, inverse, and
   composition hold on the cocycles, with composition checked also on
   invariant sections. [Maps of invariant modules](GLCRankOneHom.lean)
   identify every base-linear map with its unique compatible scalar in
   the two fixed frames over a faithfully flat cover, including nonunits.
   [Isomorphisms](GLCRankOneIso.lean) correspond precisely to compatible
   units, and gauge-equivalent cocycles are exactly those with isomorphic
   invariant modules. [Framed object recovery](GLCRankOneFramedObject.lean)
   transports the canonical coaction of any base module with a chosen
   frame over the affine cover. Its cocycle recovers the original module
   and reproduces the chosen frame after extension. [Tensor products](GLCRankOneTensor.lean)
   identify the tensor product of two invariant modules with the invariants
   of the product cocycle. The comparison is multiplication in the given
   frames after faithfully flat extension. [Tilde maps](GLCAffineTildeMap.lean)
   give actual morphisms of the associated Mathlib presheaves of base-ring
   modules; on sections they preserve local denominators and on germs
   they localize the module map. [Structure-sheaf linearity](GLCAffineTildeSheafMap.lean)
   upgrades these maps to actual morphisms of sheaves of modules on
   the affine scheme. The [affine tilde functor](GLCAffineTildeFunctor.lean)
   preserves identity and composition, takes a linear frame to an actual
   sheaf isomorphism, and compares the underlying map on whole stalks to
   localization. [The affine tilde unit](GLCAffineTildeUnit.lean) identifies
   the tilde of the regular module with the actual structure-sheaf module:
   the two local fraction predicates agree and the comparison is linear on
   every open. A chosen frame therefore gives a genuine trivialization of
   the associated sheaf. [Pushforward and pullback of the unit](GLCSchemeModulePullback.lean)
   use the actual ring map of a scheme morphism. Mathlib’s pullback
   adjunction identifies the pullback of the
   free rank-one sheaf with the free rank-one sheaf, with the expected
   structure-sheaf map as its adjoint transpose. This gives base change
   of sheaves with chosen free rank-one frames, not arbitrary tilde
   pullback or derived descent. [Scalar transport](GLCSchemeModuleScalar.lean)
   proves this comparison intertwines multiplication by a global section
   with multiplication by its pullback. On spectra this is precisely
   transport along the given ring homomorphism, including nonunits.
   [Frame-change compatibility](GLCSchemeFrameChange.lean) identifies the
   transition between two chosen affine frames with multiplication by the
   coordinate of the first frame’s generator in the second, before and after
   pullback. The product-ring regression swaps the two coordinates of a unit.
   [Framed affine base change](GLCAffineFramedBaseChange.lean) identifies
   actual pullback of the tilde sheaf with tilde of the tensor extension
   for a globally free rank-one module. The isomorphism is independent
   of the chosen global frame, and the fraction formula sees the actual
   extended tensor. For arbitrary modules, the [prime-localized comparison](GLCAffineLocalizedBaseChange.lean)
   maps from the localization at the contracted prime to the localized
   tensor extension. It maps the numerator to the pure tensor with 1 and
   the denominator to its image, and is semilinear over the map of local
   rings. [The affine comparison morphism](GLCAffineTildeBaseChangeMap.lean)
   preserves local charts on inverse-image opens and commutes with
   restriction. Semilinearity makes it a map into the actual pushforward
   sheaf, and the adjunction gives a morphism out of actual pullback.
   [Agreement with the framed comparison](GLCAffineTildeBaseChangeAgreement.lean)
   identifies this canonical morphism with the earlier isomorphism when
   a global rank-one frame exists. The general proof below does not use
   this frame. [The algebraic stalk tensor comparison](GLCAffineStalkTensor.lean)
   identifies extension along the local-ring map with the localized tensor
   module and recovers the pointwise map on the canonical pure tensors.
   Identifying this algebraic module with the stalk of the actual ringed
   pullback remains a separate step. [Affine mapping uniqueness](GLCAffineTildeHomUnique.lean)
   proves that maps from an arbitrary associated module sheaf to any
   module sheaf agree if they agree on global numerators. Existence is
   constructed by local quotients and gluing below.
   [Local quotient sections](GLCAffineTildeLocalQuotient.lean) construct the
   image of a single affine fraction in an arbitrary target module sheaf.
   The section satisfies the division equation and commutes with restriction.
   [Overlap independence](GLCAffineTildeQuotientOverlap.lean) proves that
   equal fractions, even if they agree only after multiplying by additional
   local denominators, have equal quotient images. [Gluing local quotients](GLCAffineTildeQuotientGluing.lean)
   assigns a target section to every source section, evaluates on any
   fraction chart, and commutes with restriction. [Additivity](GLCAffineTildeQuotientAdd.lean)
   follows by adding fractions on intersections of charts and using
   sheaf separatedness. [Structure-sheaf linearity](GLCAffineTildeQuotientSMul.lean)
   compares a scalar fraction and a source fraction on simultaneous charts.
   [Existence of the sheaf morphism](GLCAffineTildeFromGlobal.lean) packages
   the linear and restriction formulas and checks that the result recovers
   the specified map on global numerators. Together with uniqueness this
   gives the [affine Hom equivalence](GLCAffineTildeHomEquiv.lean), natural
   in the module and in any target module sheaf. [Affine pushforward](GLCAffinePushGlobal.lean)
   identifies actual global sections with restriction of scalars, naturally
   in the target, without a quasi-coherence hypothesis. The [canonical
   affine pullback comparison](GLCAffinePullbackHom.lean) is invertible
   for every module: precomposition with it is the composite of the
   affine Hom comparisons and the tensor and sheaf adjunctions. This is
   an ordinary sheaf-of-modules result, not a derived or stack statement.
   [Naturality](GLCAffinePullbackNatural.lean) upgrades the comparison
   to a natural isomorphism on the entire module category.
   [Scheme-module composition](GLCSchemeModuleComposition.lean) compares
   direct and iterated pushforward on the same sections and constructs
   the adjoint comparison for pullback, with its transpose formula.
   This supplies the scheme side of the affine composition diagram.
   [Scalar towers](GLCAffinePullbackTower.lean) identify iterated
   tensor extension with direct extension, naturally in the module.
   They also identify the composite affine scheme map and transport
   the scheme pullback comparison along that equality.
   [The tower comparison](GLCAffinePullbackTowerPaths.lean) identifies
   the iterated pullback followed by tensor cancellation with the direct
   pullback comparison. [The canonical Čech transition](GLCAffineCechGeometric.lean)
   applies this to the two overlap algebra structures. For an associated
   sheaf pulled back from the base, the transported scalar-extension
   coaction agrees with the geometric isomorphism through the common
   composite to the base. This comparison requires no flatness.
   [The OpenAI Math port](GLCAffineReuse.lean) detects maps on global
   sections whenever the affine evaluation counit is epi, proves this
   hypothesis for associated module sheaves, and transports principal-open
   localization across actual sheaf isomorphisms. It does not assert the
   localization property for every affine quasi-coherent sheaf yet.
   [Affine recovery](GLCAffineCechRecovery.lean) identifies the pullback of
   the sheaf of coaction invariants with the given associated sheaf when
   the algebra is flat. In tensor coordinates it sends the numerator
   `b ⊗ p` to `b • p` on every open. The comparison is natural for
   coaction-preserving maps. [On the double overlap](GLCAffineCechMap.lean)
   these maps commute with the sheaf transitions. In particular, recovery
   intertwines the canonical scalar-extension coaction, transported through
   the pullback comparison, with the given coaction.
   [The recovery square](GLCAffineCechRecoverySquare.lean) identifies
   the geometric transition of the pulled-back invariant sheaf with the
   given Čech transition via recovery. For any map of coactions, the
   first projection uses the induced map of invariant sheaves followed
   by recovery, and the second uses recovery followed by the given map.
   [Morphism descent](GLCAffineCechHom.lean) starts with associated sheaves
   on Spec B equipped with coactions. A sheaf map commutes with the two
   projection transitions exactly when its underlying module map preserves
   the coactions. For faithfully flat A → B, pullback in the recovery frames
   identifies maps between the invariant sheaves on Spec A with these
   compatible maps on Spec B. The proof recovers the unique downstairs map
   by restricting to invariants. The coactions on objects remain supplied.
   [Geometric recognition](GLCAffineCechObject.lean) removes this last
   input for the associated sheaf of a fixed B-module. The isomorphism
   from the first to the second pullback and its actual Čech triangle
   determine a unique coaction. [In tensor coordinates](GLCAffineCechRead.lean)
   the image of `1 ⊗ p` gives the coaction on `p`. The triangle gives
   coassociativity, and contraction followed by injectivity gives the
   counit without a separate diagonal law. Recognition needs no flatness.
   For flat A → B the recovery isomorphism identifies the pullback
   transition with the original one. For faithfully flat A → B the Hom
   comparison takes geometric cocycles at both ends. The chosen module
   presentation on Spec B is still required.
   [Ordinary categorical descent](GLCAffineCechCategory.lean) bundles these
   comparisons for faithfully flat A → B. Downstairs the category is
   induced by tilde on A-modules, with all scheme-module maps. Upstairs
   the objects retain a B-module presentation, compatible A-action and
   geometric Čech cocycle. Morphisms are sheaf maps commuting with the
   two projections. The forward functor agrees naturally with scheme
   pullback and its canonical transition. The inverse takes invariant
   sheaves and acts by the geometric Hom comparison. In pullback
   coordinates the counit is the recovery isomorphism, and applying
   the unit followed by recovery gives the pullback comparison.
   [Base change](GLCAffineCechBaseChange.lean) compares these equivalences
   for a commuting square of faithfully flat affine covers over A → C.
   It uses the invariant module to choose the new presentation. A natural
   isomorphism identifies its underlying sheaf with ordinary pullback on
   the cover. On the double overlap it intertwines the new transition
   with the pullback of the old one along the induced map of fiber products.
   The forward and inverse comparisons commute with the recovery counits.
   This includes cartesian squares and retains the associated-module
   presentations on both sides.
   [Affine recognition](GLCAffineFractions.lean) removes this input. A
   section must locally be a fraction of a global section, and each
   global section vanishing near a prime must be annihilated by a scalar
   outside that prime. These conditions are equivalent to the canonical
   evaluation map from the associated sheaf of global sections being an
   isomorphism. It suffices that restriction from the whole affine to a
   basis of principal opens be module localization.
   [Descent without presentations](GLCAffineCechIntrinsic.lean) proves
   the ordinary faithfully flat equivalence for actual sheaves satisfying
   this criterion. It transports the supplied geometric triangle by
   evaluation and compares the forward functor and transition with scheme
   pullback. The pin defines `SheafOfModules.IsQuasicoherent` via local
   generators and relations. The slice argument below obtains the
   localization criterion from those local presentations (Stacks, Tag 01I7).
   [Local fractions](GLCAffineFractions.lean) proves the gluing
   step on a finite principal refinement of the actual site cover. One
   common power clears lifts and a second kills their differences on
   overlaps. Locally split finite free generator maps suffice, including
   local line frames. For a general Mathlib presentation (Tag 01BD),
   `of_data` needs right exactness of its two maps on sections over each
   principal subopen and denominator clearing for the free terms there.
   `of_finite_presentation` proves the latter for finite coproducts, so
   only right exactness remains in that case. A sheaf epimorphism alone
   supplies no sectionwise surjectivity argument here.
   [Affine cokernels](GLCAffineFractions.lean) closes this step for
   a presentation on the whole affine chart. The affine mapping property
   identifies the sheaf cokernel of an associated map with the associated
   algebraic quotient. Independent localization of sections on D(r)
   gives exactness and surjectivity. `presentation_sections` applies to
   Mathlib’s generator and relation maps, and `presentedAt_restrict`
   verifies the section test for their restrictions. The argument needs
   neither a splitting nor finite rank. In `of_presentations` each member
   of a cover can use a different ambient presented sheaf.
   [Slice transport](GLCAffineFractions.lean) removes the ambient
   presentation hypothesis. For an affine open immersion landing in U,
   restriction by image opens is left adjoint to direct image on the
   slice. At equality of opens, `sliceEquivalence` makes this an equivalence.
   Restriction carries arbitrary free terms and the actual presentation
   cokernel to the affine chart. `GLCAffineSlice.sections` proves right
   exactness there on every principal open. Taking the charts Spec R_g
   inside each U and tracking scalar actions gives `clear_slice`.
   The finite refinement then gives `GLCAffineSlice.fractions` and
   `eval_isIso` for any Mathlib `IsQuasicoherent` module on Spec R.
   The nonsplit quotient by 2 is nonzero on the chart Spec ℤ[1/3] and
   vanishes on its principal open D(2/1).
   [Affine QCoh](GLCAffineCechIntrinsic.lean) proves the converse by
   taking free covers of a module and the kernel of the first cover, then
   transporting the cokernel to the terminal slice. Thus
   `GLCAffineQCoh.affine` identifies modules with the full subcategory
   cut out by Mathlib’s `IsQuasicoherent`. Its inverse uses actual global
   sections and its counit is evaluation. For one faithfully flat affine
   cover, `GLCAffineQCoh.descent` identifies the same subcategory
   with quasi-coherent sheaves upstairs equipped with a geometric Čech
   cocycle. The underlying forward functor is naturally isomorphic to
   scheme pullback. Writing the matching datum and reading it back
   preserves the transition exactly. The quotient by 2 remains nonsplit
   as a morphism of descent data over the diagonal map ℤ → ℤ × ℤ.
   This calculation is confined to ordinary affine descent.
   [Affine vector bundles](GLCAffineCechIntrinsic.lean) uses actual
   pullbacks to principal opens and finite coproducts of the structure
   sheaf. Frames on this basis imply Mathlib quasi-coherence by the
   slice comparison. Both `ofLocal` and `ofMatching` infer that predicate.
   Localizing the relations of a finite free cover gives finite
   presentation without Noetherian hypotheses. The free locus then
   identifies the condition with finite projectivity. The equivalences
   `GLCAffineBundle.affineBundles` and `descentBundles` retain all maps
   and restrict further at every fixed rank. Rank is computed on the
   localized global sections and agrees over primes lying above one
   another by the residue-field comparison. The nonzero summand cut out
   by (1,0) over ℚ × ℚ has no global free frame, even after the diagonal
   faithfully flat extension to two copies of this ring.
   [Framed affine lines](GLCAffineCechIntrinsic.lean) identifies actual
   first-to-second pullback isomorphisms satisfying the triangle with
   normalized units in B ⊗[A] B. A gauge w may change the chosen frame.
   It multiplies the coefficient by w⁻¹ ⊗ w. The groupoid equivalence
   `GLCAffineLine.lines` uses faithful flatness to descend to exactly
   those bundles admitting a free line frame over the specified cover.
   The tensor comparison uses the associated sheaf of the module tensor
   product and computes multiplication on the actual global sections.
   [Picard coherence](GLCAffineCechIntrinsic.lean) gives the gauge
   groupoid its symmetric tensor and equips `GLCAffinePicard.gamma`
   with Mathlib's strong braided structure. The functor takes global
   sections of these descended sheaves. It uses the invariant
   presentations to descend arrows and checks the original gauge
   after pullback. Its tensorator is exactly `tensorSections`.
   Inverting the coefficient gives a tensor inverse whose sections
   are the linear dual, with evaluation computed by multiplication
   upstairs. The cover remains fixed. No assertion is made that every
   line bundle splits on it.
   [Degree on the two-chart line](GLCAffineCechIntrinsic.lean) applies
   affine recognition to the actual chart sheaves of
   [Twist.Datum](GLCProjectiveLineTwist.lean) over a field. Local finite
   freeness and rank one at every prime give chart frames over the PID
   k[X]. In these frames the infinity-to-zero transition is c X^z.
   `GLCProjectiveDegree.classify` gives the unique twist up to chart
   isomorphisms commuting with all transitions. In tensor frames the
   transitions multiply, so the exponents add. This classifies gluing
   data on this cover and does not compare to arbitrary sheaves on Proj.
   [Global degree](GLCTwoChartReverseDescent.lean) applies this result
   on the glued scheme `TwoChart.model k`. The definition
   `GLCProjectiveGlobal.Line` tests local finite freeness and rank one
   on both actual chart pullbacks, without supplied frames.
   `classify_line` gives a unique integer twist up to global isomorphism,
   using the matching-pair reconstruction and its chart comparison.
   Conversely `effective` realizes every rank-one gluing datum on this
   cover. Multiplication of chart coordinates glues on arbitrary opens
   and represents the sheaf tensor product against all module sheaves.
   The resulting degree adds. No identification with Mathlib's Proj
   or general Picard stack is used.
   [Ordinary line connections](GLCTwoChartReverseDescent.lean) on this
   same model use the relative differential into the twist −2.
   `signed_universal` proves its universal property against arbitrary
   module sheaves, with Kähler frames dX and −dY on the charts.
   `IsConnection` asks for an additive sheaf arrow satisfying Leibniz
   on every open with a target representing the sheaf tensor product.
   `chart_law` and `extract_forms` recover regular chart potentials
   from that arrow. The infinity generator is X^z times the zero
   generator, so the logarithmic class has residue z and must vanish.
   In characteristic zero `connection_iff` gives existence exactly in
   degree zero. `horizontal_trivial` identifies each such operator with
   the ordinary relative differential as a sheaf arrow. This calculation
   uses only the glued two-chart scheme.
   [Standard binary Proj](GLCProjectiveStandard.lean) identifies
   that scheme over Spec k by sending the first affine coordinate to
   T₁/T₀. The shift sheaves use the degree-n fractions in the basic
   open localizations and the inversion transition X^n. Their
   [tensor comparison](GLCProjectiveShiftProduct.lean) identifies
   multiplication of homogeneous fractions with addition of twists.
   [Relative line connections](GLCProjectiveStandardConnection.lean)
   use the universal k-derivation on Proj with values in shift −2.
   The signed residue of the transition is n. Over a characteristic-zero
   field a connection exists exactly in degree zero.
   [Fiber at the origin](GLCProjectiveStandardFiber.lean) uses pullback at
   T₁/T₀ = 0 and sections on Spec k. For actual sheaves locally free of
   rank one on both charts, `GLCProjectiveGlobal.OnProj.AtOrigin.equivalence`
   identifies horizontal maps with linear maps of one-dimensional
   vector spaces. Its `groupoid` restricts to isomorphisms, giving the
   ordinary field-valued line-connection calculation relevant to
   rank-one de Rham local systems. `tensor_natural` compares represented
   tensor products. The core proofs use Leibniz and leave
   curvature, families, stacks and derived comparisons to separate steps.
   [The affine Čech sheaf transition](GLCAffineCechSheaf.lean) identifies
   the two actual projection pullbacks by transporting the existing
   linear transition. On fractions it applies that map to the numerator.
   [The triple overlap](GLCAffineTripleOverlap.lean) is identified with the
   actual iterated fiber product. Its three pair projections are given by
   insertion of the unit in the missing tensor slot, and their component
   identities are checked as scheme morphisms.
   [The triple-overlap sheaf transitions](GLCAffineTripleSheaf.lean)
   identify the endpoints of all three pullbacks using those identities.
   [The associated-sheaf Čech cocycle](GLCAffineCechSheafCocycle.lean)
   proves that the transitions on faces 12 and 23 compose to the transition
   on face 13 as isomorphisms of sheaves. The proof uses the three shared
   endpoint isomorphisms to reduce the equality to the normalized triangle.
   This establishes the cocycle for a given coaction datum on the affine
   triple overlap. Global effectiveness of sheaf descent remains separate.
   [The triple-overlap scalar models](GLCAffineTripleScalar.lean)
   identify each of those endpoint pullbacks with its corresponding tensor
   extension. The three copies of the triple ring have the same underlying
   ring and keep the three algebra structures distinct.
   [The shared third endpoint](GLCAffineCechRightAlignment.lean) identifies
   the normalized right isomorphisms of faces 13 and 23 with the same
   direct third-slot pullback isomorphism.
   [The first route through the 12 face](GLCAffineTripleFirstTower.lean)
   fixes the actual algebra tower and tensor cancellation, checks the
   iterated transpose formula, and names the direct transpose with the
   same source and target. It evaluates the iterated route on every global
   numerator. [The shared first endpoint](GLCAffineCechFirstEndpoint.lean)
   uses the scalar tower comparison to identify the normalized left
   isomorphisms of faces 12 and 13 with the same direct first-slot
   pullback isomorphism. [The middle endpoint](GLCAffineCechMiddleEndpoint.lean)
   identifies the normalized right isomorphism of face 12 and the normalized
   left isomorphism of face 23 with the direct second-slot isomorphism.
   The first uses the right overlap algebra and the second uses the left.
3. **Start spectral geometry at the affine comparison.** Review the
   perfect-complex and graded-Hom descent candidates from the Weil project
   and the derived module localization from Stacks. Demand a statement
   about actual rings/modules and base-change maps with the required
   hypotheses. Reserve derived LocSys, QCoh/IndCoh and nilpotent support
   for separate stages; these affine results do not construct them.

   A separate rank-one algebra test starts with the [augmented exterior
   algebra](GLCSpectralExterior.lean) on ε of degree −1. The [semifree
   resolution](GLCSpectralResolution.lean) has generators eₙ in degree
   −2n, with d(e₀) = 0 and d(eₙ₊₁) = εeₙ. A k-linear contraction checks
   exactness. In the [signed Hom calculation](GLCSpectralClasses.lean),
   Hom to the augmentation has zero differential and one copy of k in
   each nonnegative even degree. The backward shift represents a degree
   two endomorphism class whose composition square survives in degree
   four. These calculations hold over any field. They give no
   identification with a stack of local systems or its sheaf cohomology.

   At the unit of the one-dimensional torus, the [Laurent
   calculation](GLCSpectralLaurentUnit.lean) resolves evaluation at 1
   over A = k[z,z⁻¹] by the two free terms A → A in degrees −1 and 0,
   with differential multiplication by z−1. Tensoring this resolution
   over A with k gives zero differential. Its tensor algebra comparison
   sends the odd basis element to the same nonzero ε above. The chain
   lifts of z ↦ z² and z ↦ z⁻¹ have factors z+1 and −z⁻¹, so act by 2
   and −1 on ε, respectively. This computes a free-resolution model
   of k ⊗ᴸ_A k. The hemisphere description in [BZSV, Remark 13.4.1,
   p. 285](https://math.jhu.edu/~sakellar/BZSVpaperV2.pdf#page=285)
   motivates the unit self-intersection. Neither a Betti stack nor a
   comparison with the based signed Čech complex is constructed here.

   The [projective resolution comparison](GLCSpectralLaurentTor.lean)
   reindexes the two terms in homological degrees 1 and 0. The
   augmentation is a quasi-isomorphism in A-modules. Under Mathlib's
   left-derived functor of tensoring with k in the first slot, evaluation
   on k identifies with the tensor of this resolution in the homotopy
   category. The proof uses the zero tensor differential to obtain
   Tor₁ᴬ(k,k) ≅ k as A-modules, with A acting by evaluation at 1.
   The multiplication and signed lifts above remain computations on
   the explicit resolution. No comparison of derived algebra structures
   or functoriality of Tor under a change of rings is asserted.

   For this Laurent augmentation the subsequent [change-of-rings
   calculation](GLCSpectralLaurentAction.lean) constructs the degree-one
   comparison on Mathlib’s Tor object. For an endomorphism σ of A
   preserving evaluation, it lifts the identity on k to a chain map
   from the free resolution to its restriction along σ. The induced
   tensor map sends a ⊗ x to a ⊗ g(x) in both degrees. Applying homology
   and the projective-resolution comparison gives the same Tor map for
   every such lift of this resolution. The explicit lifts above give
   precisely this map. The exterior coordinate intertwines it with the
   action on the odd line. Over ℚ the nonzero class with coordinate 1
   goes to coordinates 2 and −1 under squaring and inversion.
   This comparison is specific to degree one and this augmented ring.
   It makes no assertion about multiplication on a derived algebra.

   The [degree profile and composition law](GLCSpectralLaurentProfile.lean)
   complete this calculation for k over A at z = 1. Mathlib’s module Tor
   is isomorphic to k in degrees zero and one and vanishes above one.
   On Tor₁, applying F and then H uses the lift coefficient
   H.factor · H.sub(F.factor). The resulting comparison maps preserve
   identity and composition. Squaring followed by inversion acts by −2.
   In characteristic two squaring acts by zero and inversion acts by
   the identity on the nonzero Tor₁ line. These are additive comparisons
   for this Laurent augmentation only.

   The [signed test-line comparison](GLCSpectralLaurentSign.lean)
   identifies the degree −1 line in the tensored free resolution with
   degree-zero homology of the based Čech–de Rham test for a coefficient
   in degree −1. It sends 1 ⊗ ε to the shifted class of dX/X with residue
   one. Squaring intertwines the existing doubling action. Pulling back
   overlap forms by X ↦ X⁻¹ with Čech order fixed gives the minus sign.
   Swapping the charts would introduce another sign and move the base
   point. This is a chosen linear identification of test vectors only.

   For arbitrary Laurent coefficient modules, the same resolution computes the
   [Tor profile](GLCSpectralLaurentCoeff.lean): the kernel of multiplication by
   z−1 in degree one, its cokernel in degree zero, and zero above degree one.
   The rational unipotent test sends 1 to a nonzero ε in the kernel which
   vanishes in the cokernel. Only the second input is resolved.

   The [split conormal comparison](GLCSpectralSplitConormal.lean) uses Mathlib’s
   square-zero section/retraction equivalence. It takes the degree-one Tor
   generator to the actual augmentation-ideal class, then to the nonzero
   logarithmic differential at the unit. This is not a global comparison.

   The [conormal action comparison](GLCSpectralConormalAction.lean) intertwines
   the degree-one Tor action with Mathlib’s ideal-quotient map for every
   coefficient-preserving lift and every class. The coordinates for squaring
   and inversion are +2 and −1. This asserts no higher-dimensional comparison.

   The [K-projectivity test](GLCSpectralProjective.lean) lifts cycles
   recursively on this basis. Signed Hom from the resolution into any
   acyclic target with the exterior action is acyclic. The [countable
   coproduct](GLCSpectralSum.lean) of k[2n] has zero differential and
   trivial ε action. Degree-zero maps from the resolution to this sum
   form the [product of the individual Hom spaces](GLCSpectralNoncompact.lean),
   also after taking homotopy classes. The canonical comparison includes
   the direct sum. It misses the map sending eₙ to 1 in summand n because
   no homotopy can change any component. This verifies the explicit
   obstruction on a K-projective resolution.

   For [strict exterior dg modules](GLCSpectralDG.lean), the underlying
   total space is generated by homogeneous elements and single-degree
   linear forms separate each piece. Quasi-isomorphisms are specified
   by surjectivity on cohomology and reflection of boundaries. The
   [signed cone](GLCSpectralLift.lean) gives lifting and reflection of
   homotopies out of P. A [cylinder](GLCSpectralCylinder.lean) identifies
   homotopic maps after inversion. In [any ordinary localization at these
   maps](GLCSpectralLocalization.lean), maps from the augmentation module
   are naturally the homotopy classes of maps from P. The comparison
   sends f to the inverse of the localized augmentation followed by f.

   The [even shifts](GLCSpectralEven.lean) and their [sum of resolutions](GLCSpectralFamily.lean)
   show that the localized injections of k[2n] still exhibit a
   [coproduct](GLCSpectralCoproduct.lean). The [localized diagonal](GLCSpectralDerivedTest.lean)
   separates each coordinate projection from the zero linear map, so
   it cannot factor through any finite subcoproduct. In a preadditive
   localization it also has no finite sum expression in the legs.
   This concerns this exterior algebra and this countable family only.

   For the [regular dg module A](GLCSpectralFree.lean), a strict map
   is specified by the image of 1, a degree-zero cycle. Homotopies
   correspond to differences by boundaries. [Localized evaluation](GLCSpectralFreeLocalization.lean)
   therefore identifies maps out of A with H⁰, naturally in the target.
   For the [same countable coproduct](GLCSpectralContrast.lean) of k[2n],
   the direct sum comparison in these H⁰ coordinates is an equivalence
   and each leg acts by postcomposition. Every map from A factors uniquely
   through the zeroth leg. Precomposing the infinite-support diagonal
   with A → k gives that leg composed with A → k, a nonzero class.

   For families indexed in the field universe, [dg direct sums](GLCSpectralDirectSum.lean)
   are strict coproducts. [Signed shifts](GLCSpectralShift.lean) realize
   Hⁿ as H⁰ after translation. The [cohomology comparison](GLCSpectralSumCohomology.lean)
   identifies Hⁿ of each sum with the direct sum of the Hⁿ of the terms,
   naturally for componentwise maps. In particular, sums preserve
   quasi-isomorphisms.

   The [localized coproduct theorem](GLCSpectralSumLocalization.lean)
   takes a quasi-isomorphism Rᵢ → Fᵢ for each term, with postcomposition
   by any quasi-isomorphism inducing a bijection on homotopy classes out
   of Rᵢ. The strict sum injections then exhibit an ordinary localized
   coproduct. [Evaluation on A[−n]](GLCSpectralCompactTest.lean) identifies
   maps to X with Hⁿ(X). For every family, maps to the localized dg sum
   have finite support and factor through the image of a finite subsum.
   With the supplied replacements, both sums are coproducts in the
   localization, giving the finite-factorization compactness test for
   every shift of A.

   [Semifree attachments](GLCSpectralAttachment.lean) adjoin a family
   of generators e of degrees n with de = z and image y, given dz = 0
   and dy = f(z). The signed cone gives d(εe) = −εz. The [all-cells
   step](GLCSpectralCellStep.lean) hits every target cycle, and on
   cohomology the kernel of the inclusion from the old stage equals
   the kernel of its map to the target. [Null-homotopies into acyclic
   modules](GLCSpectralCellLift.lean) extend with their previous values
   fixed. The [cone and its shift](GLCSpectralNullTest.lean) turn this
   null-homotopy test into lifting and reflection across quasi-isomorphisms.

   Starting at zero, the [sequential union](GLCSpectralUnion.lean)
   uses the module direct limit with injective stage maps. The resulting
   [K-projective replacement](GLCSpectralReplacement.lean) is a
   quasi-isomorphism for every exterior dg module. A kernel cycle has
   a finite-stage representative and acquires a primitive one stage
   later. Recursive extension of null-homotopies gives K-projectivity
   at the union. Thus the localized coproduct and finite-factorization
   results above hold for every family in the stated universe without
   further replacement hypotheses. These are ordinary localization
   statements for this algebra.

   The [degree-two self-map](GLCSpectralFirstCell.lean) s : P → P[2]
   drops coefficient zero of the augmentation resolution P. It is
   surjective with kernel the first free cell A. Its [signed cone](GLCSpectralPeriodCone.lean)
   deformation retracts onto A[1]. In coordinates (y,x) ∈ P[2] ⊕ P[1],
   the differential is (dy + sx, −dx), the projection is x₀ + εy₀,
   and the homotopy is (0,ty), where t inserts a leading zero.

   The [degree-zero fractions](GLCSpectralPeriodic.lean) of a target X
   form the direct limit of homotopy classes [P,X[2n]] under
   precomposition by s with the corresponding shift. This set-valued
   functor inverts quasi-isomorphisms and s. Its value on the
   [augmentation](GLCSpectralPeriodValue.lean) is equivalent to k,
   and its values on [free shifts and the cone](GLCSpectralPeriodicFree.lean)
   are singletons. In the [ordinary localization](GLCSpectralPeriodLocalization.lean)
   at quasi-isomorphisms and this one arrow s, the augmentation becomes
   isomorphic to its two-degree shift. Its identity remains distinct from
   the image of the zero map, and it is nonisomorphic to the cone and to
   every free shift.

   A [signed cone contraction](GLCSpectralConeInverse.lean) gives a
   strict inverse up to dg homotopy by taking its lower-left block.
   With K-projective endpoints an acyclic cone suffices.
   [Cone realizations](GLCSpectralExact.lean) are functors to a
   pretriangulated category that invert quasi-isomorphisms, have natural
   shift comparisons, and take each signed cone diagram with its actual
   boundary to a distinguished triangle. Postcomposition by a Mathlib
   triangulated functor preserves these conditions.

   For such realizations, inverting s is equivalent to killing A,
   equivalently all its shifts. [Finite constructions](GLCSpectralFiniteCells.lean)
   start with A and close under shifts, signed cones and retracts in
   the quasi-isomorphism localization. This includes finite filtrations
   by finite batches of the cells above. [Factorization](GLCSpectralCellInversion.lean)
   through the ordinary period localization is equivalent, for these
   realizations, to killing all finite constructions and to inverting
   all maps whose cones have finite constructions.

   [Degree −1 cohomology](GLCSpectralPeriodObstruction.lean) shows
   the ordinary period localization itself cannot preserve the cone
   triangle of s. It inverts s between two objects with vanishing H⁻¹,
   while ε on A and 1 on A[1] survive. In contrast, [ordinary localization
   at quasi-isomorphisms and all finite-construction cone maps](GLCSpectralCellLocalization.lean)
   kills these finite constructions. The canonical comparison from the
   period localization is not faithful. No triangulation of the latter
   construction or identification with a Verdier quotient is claimed.

   For a complementary calculation over a field k, take t of degree 2.
   [Strict Hom from P](GLCSpectralProductHom.lean) has degree i term
   ∏ₙ M^(i−2n) by evaluation on the semifree generators. On these
   sequences D(x)ₙ = d(xₙ) − εxₙ₋₁ with x₋₁ = 0. Precomposition by the
   period advances the sequence by one place, giving the
   [polynomial action](GLCSpectralPolynomialDG.lean).
   [Cone coordinates](GLCSpectralHomCone.lean) respect this action and
   the signed differential. K-projectivity then proves that
   [postcomposition preserves quasi-isomorphisms](GLCSpectralHomQuasiIso.lean).
   For the actual map s from P to P[2], [a homotopy](GLCSpectralPeriodAction.lean)
   compares postcomposition by s to t. Both augmentations induce
   quasi-isomorphisms, and the square commutes on cycles.

   [Hom into k](GLCSpectralAugmentedPolynomial.lean) is k[t] with zero
   differential. [Hom into A](GLCSpectralFreePolynomial.lean) is two
   polynomial copies with generators of degrees 0 and −1 and differential
   (p,q) ↦ (0,−tp). [Projection to the constant term of q](GLCSpectralFreeDual.lean)
   is a polynomial-linear quasi-isomorphism to k[1] with t acting by zero.
   [Flat Laurent extension](GLCSpectralLaurentGrades.lean) on these two
   polynomial models uses [actual tensor products](GLCSpectralLaurentTensor.lean).
   The [free test contracts](GLCSpectralLocalizedFree.lean) by
   (a,b) ↦ (−t⁻¹b,0), while [every integral power survives](GLCSpectralLocalizedPoint.lean)
   for the augmentation, including the inverse in degree −2.
   [The contrast](GLCSpectralKoszulTest.lean) with ordinary period inversion
   concerns these two tests. This calculation supplies neither a general
   quotient comparison nor an identification with a stack.

   **The integer character factor.** For a field k, take the
   [product over all integers](GLCSpectralWeights.lean) of the strict exterior
   dg module category. There is no finite support condition on objects.
   Translation by m reads weight d−m at d, preserving cochain degree, the differential
   and ε. Thus the object supported at 0 moves to weight 1 for m = 1.
   Under the [strict equivalence](GLCSpectralWeightEquivalence.lean) with
   dg modules carrying a right Laurent coaction, this convention
   [multiplies the Laurent factor by T^m](GLCSpectralWeightCharacter.lean).
   The coaction uses the actual Laurent coalgebra and tensor product.
   Its [orthogonal projectors](GLCSpectralWeightCoaction.lean) give
   a finite expansion for each vector, and [strict equivariant maps](GLCSpectralWeightFunctor.lean)
   correspond to arbitrary weightwise dg maps.

   For the [four tests](GLCSpectralWeightTests.lean) take the product
   of the ordinary localizations at quasi-isomorphisms. Compactness means
   factorization of every map to a coproduct through a finite subcoproduct,
   for index types in the universe of k. [A free module in one weight](GLCSpectralWeightCompact.lean)
   passes, as do its cochain shifts. The single-weight augmentation fails
   by the diagonal into the coproduct of shifted augmentations.
   For either module repeated in every weight, the
   [identity on the coproduct of weight slices](GLCSpectralWeightSlices.lean)
   fails the test at any omitted weight. Neither constant family is
   isomorphic to a single weight. These are algebraic tests motivated
   by Arinkin–Gaitsgory, Remark 11.2.7. No identification with a geometric
   pushforward, Hecke functor or stack category is made.

   **Compact families.** The [general criterion](GLCSpectralWeightCriterion.lean)
   in this product is finite support and compactness of every nonzero
   component. Support is computed after localization. Compactness uses
   the finite subcoproduct factorization definition above. Evaluating
   [a finite factorization of the identity](GLCSpectralWeightNecessity.lean)
   on the coproduct of weight slices shows that every omitted component
   is zero. Each slice is a retract, and
   [evaluation preserves its coproduct witnesses](GLCSpectralWeightEvaluation.lean).
   Conversely, enlarge all the component factorizations to the
   [finite union](GLCSpectralWeightUnion.lean) of their index sets.
   The criterion is invariant under every permutation of the weights.

   The [product functor](GLCSpectralWeightLocalization.lean) is itself
   an ordinary localization of the strict family category at weightwise
   quasi-isomorphisms. For infinitely many weights we use
   [one simultaneous replacement and cylinder](GLCSpectralWeightRoofs.lean)
   to compare maps out of K-projective families. The equivalence with
   strict Laurent coactions then gives an
   [ordinary localization at underlying quasi-isomorphisms](GLCSpectralWeightTransport.lean).
   Its criterion uses the actual weight spaces of the coaction.
   [Acyclic components](GLCSpectralWeightDerivedSupport.lean) contribute
   no support, even when they have nonzero differentials. Neither a
   classification of compact exterior modules as perfect nor a comparison
   with compactness in a coherent ∞-category is used.

   **Period telescope.** Write `B = k[t]`, `|t| = 2` and `L = k[t,t⁻¹]`.
   For a strict polynomial complex with a compatible ambient B-module
   structure, take the [direct sum of M[2n]](GLCSpectralTelStages.lean)
   for n ≥ 0. Let S send stage n to stage n+1 by t. The
   [signed cone](GLCSpectralTelCone.lean) of 1−S has differential
   `(dy + (1−S)x, −dx)`. The [comparison](GLCSpectralTelComparison.lean)
   sends stage n of y to `t⁻ⁿ ⊗ yₙ` in L ⊗_B M. Its grading there is the
   span of such tensors for homogeneous yₙ of degree j+2n in degree j.
   [Clearing finitely many stages](GLCSpectralTelExact.lean) and the
   [localization kernel test](GLCSpectralTelTensor.lean) prove a
   quasi-isomorphism even when t acts with torsion.

   The [closed fiber](GLCSpectralTelFiber.lean) is the cone of the
   stage-zero map shifted by −1. For the [regular module](GLCSpectralTelRegular.lean)
   projection to principal parts gives a [quasi-isomorphism to (L/B)[−1]](GLCSpectralTelClosed.lean).
   The class of t⁻ⁿ survives in degree 1−2n for n > 0. Every
   [principal part](GLCSpectralTelParts.lean) is killed by some power
   of t, with no common exponent. The [Laurent tensor](GLCSpectralTelLocal.lean)
   kills L/B and acts by the canonical isomorphism on L-modules.
   [Graded idempotence and fiber acyclicity on L](GLCSpectralTelFinal.lean)
   follow directly. These are affine complex calculations. They give
   no identification with a Verdier quotient or global singular support.

   **Natural localization triangle.** For a strict graded polynomial
   complex M over a field, the [canonical B-action](GLCSpectralGammaCanonical.lean)
   on its ambient vector space is evaluation at the given degree-two
   operator. Write `U = L ⊗_B M`. The [unit](GLCSpectralGammaUnit.lean)
   sends x to 1 ⊗ x via the telescope comparison. The [signed fiber](GLCSpectralGammaCone.lean)
   Γ(M) = Cone(M → U)[−1] has terms Uⁱ⁻¹ × Mⁱ and differential
   `(y,x) ↦ (−dy − 1 ⊗ x, dx)`.
   The [tensor maps](GLCSpectralGammaNatural.lean) and [cone squares](GLCSpectralGammaSquare.lean)
   give a [natural sequence](GLCSpectralGammaFunctor.lean)
   `M[−1] → U[−1] → Γ(M) → M → U` for all strict morphisms.
   The maps respect [identity and composition](GLCSpectralGammaLaws.lean).
   [Cycle computations](GLCSpectralGammaExact.lean) give
   [exactness on the actual cohomology maps](GLCSpectralGammaTriangle.lean)
   at each interior term.

   [Clearing homogeneous denominators](GLCSpectralGammaClear.lean) and
   killing the remaining kernel element proves that each
   [class in Γ(M)](GLCSpectralGammaTorsion.lean) is killed by a
   [power of t](GLCSpectralGammaPower.lean).
   [Localization kills every such complex](GLCSpectralGammaVanish.lean).
   In particular U applied to Γ(M) is acyclic and the natural projection
   Γ(Γ(M)) → Γ(M) is a quasi-isomorphism. The
   [free module](GLCSpectralGammaPoles.lean) gives classes of every
   exact positive annihilation exponent, so no uniform bound holds.
   For [B/(t)](GLCSpectralGammaExamples.lean) the projection Γ(M) → M
   is already a quasi-isomorphism. These statements concern strict
   complexes and their cohomology. No derived recollement is constructed.

   **Recognizing the two outputs.** For any strict polynomial complex M,
   the [fiber projection](GLCSpectralTestKernel.lean) Γ(M) → M is a
   quasi-isomorphism exactly when each cohomology class is killed by
   some power of t. Exactness identifies these classes with the kernel
   of localization. The [unit](GLCSpectralTestCriteria.lean) M → L ⊗_B M
   is a quasi-isomorphism exactly when every
   [linear period map](GLCSpectralTestPeriod.lean) Hⁱ(M) → Hⁱ⁺²(M)
   is an isomorphism. For surjectivity, [lift a localized cycle](GLCSpectralTestLift.lean)
   after multiplying by a power of t. Use [iteration](GLCSpectralTestPowers.lean)
   to divide its class back in M, then [cancel the same power](GLCSpectralTestDivision.lean)
   on Laurent cohomology. Both criteria are invariant under
   quasi-isomorphisms, and their [intersection](GLCSpectralTestIntersection.lean)
   consists exactly of acyclic complexes.

   Among the [basic examples](GLCSpectralTestExamples.lean), B passes
   neither test, B/(t) passes only the fiber test and L passes only the
   localization test. In [L ⊕ B/(t)](GLCSpectralTestSum.lean) one
   nonzero degree-zero class survives localization while another dies.
   The [cone of the identity of B/(t)](GLCSpectralTestStrict.lean) passes
   both tests even though its localization map fails to be a strict
   isomorphism of complexes.
4. **Test external code before merging.** DerivedAlgGeo is the first
   candidate for replacing overlapping DG machinery; compare on the same
   complexes and require agreement on identities, composition and signed
   shifts, not merely equivalence at H⁰. ∞-Cosmos is the candidate for the
   higher machinery, not proof that a usable stable category is available.
   Port a small audited slice if possible; test a full toolchain upgrade
   separately only if it removes a concrete blocker.

For proof compression, keep two ledgers: which formal glue is removed
and which mathematical input is removed. For example, the compact-stage
comparison isolates the eventual coconnectivity estimate rather than
proving it. At the other end, the triangle shortcut avoids using the
category of modules at the final implication, but not the geometric
proof of the tensor description or of invertibility of the algebra unit.

### Multiplication on the affine Laurent torus

[Multiplication](GLCLaurentProduct.lean) acts by n ↦ (n,n) in k[ℤ²].
Its Kähler pullback takes dlog X to dlog X₁ + dlog X₂. Evaluation at
one kills the form. [Restriction to the diagonal](GLCLaurentProductPower.lean)
recovers the existing power map for p = 2 and doubles dlog X.
The inclusion of constant logarithmic forms commutes with these
pullbacks before passing to cohomology. The diagonal also sends
X₁/X₂ to 1, so projecting onto weight zero need not commute.

[The logarithmic frame](GLCLaurentProductForms.lean) identifies the
Kähler module with two copies of the Laurent ring. The determinant
realizes its exterior square by the alternating universal property.
In the [three-term de Rham complex](GLCLaurentProductDeRham.lean),
d(a,b) = E₁ b − E₂ a for the Euler derivations. In characteristic zero
contraction on each nonzero weight uses the reciprocal of its first
nonzero coordinate. The three homotopy identities reduce closed forms
to their constant coefficients. The audit checks weights (2,−3) and
(0,3), including the minus sign of the second interior product.
This calculation concerns the affine torus only.

### Cosimplicial invariant forms

[The invariant model](GLCTorusAtlas.lean) in arity n and form degree p
is the space of alternating p-covectors on kⁿ. Pulling vertex potentials
back along a monotone map and taking edge differences gives a strict
cosimplicial object. Inner faces add adjacent logarithmic increments,
outer faces forget an edge and codegeneracies insert a zero increment.

[Normalization](GLCTorusNormalize.lean) intersects the kernels of all
codegeneracies. An omitted index on a tuple of distinct basis vectors
forces the corresponding coefficient to vanish. Only the determinant
line in bidegree (n,n) survives, in total degree 2n. The alternating
coface differential vanishes there. The invariant algebra has zero
internal differential by construction.

[Signed concatenation](GLCTorusProduct.lean) uses the sign (−1)^(mn).
For the degree-two generator its square is minus the ordered two-form,
as checked on arbitrary vectors by the Alexander–Whitney front and back
pullbacks. Coordinate squaring acts by 2^p, hence by 2 and 4 on the
generator and its square. [The Laurent comparison](GLCTorusLaurent.lean)
checks the one-to-two faces, unit, squaring on one variable and the
signed product against Kähler forms. This does not compute atlas
hypercohomology or compare all arities with Laurent de Rham complexes.

### Invariant determinants and the exterior resolution

[Even endomorphism classes](GLCSpectralYoneda.lean) are computed on
the semifree resolution P. Projection to the augmentation determines
an even cycle already before taking its quotient. Indeed, a cycle
with zero projection vanishes on each generator by induction, since
an even boundary in P is zero. The power sⁿ of the degree-two shift
therefore represents the class with coefficient one in degree 2n.
Composition of representatives defines the product on those quotients.

[The comparison](GLCTorusYoneda.lean) sends the ordered determinant
in arity n to (−1)^(n(n−1)/2) times sⁿ. It takes signed concatenation
to composition in every arity. In degrees 0, 2 and 4 the images are
the identity, s and −s². Thus the previously checked front/back
square of the degree-two generator goes to s².

[Restriction](GLCSpectralDilation.lean) along ε ↦ tε has a chain lift
sending eₙ to tⁿ eₙ and εeₙ to t^(n+1) εeₙ. This gives compatibility
with coordinate squaring at t = 2. [In the ordinary localization](GLCSpectralYonedaMaps.lean)
at quasi-isomorphisms the comparisons identify the same classes with
maps from the augmentation to its even shifts. Composition uses the
shifted representatives and restriction uses the induced functor.
These are comparisons of explicit algebraic models. No geometric
identification of the invariant rows with atlas hypercohomology is used.

### Universal logarithmic one-forms in every arity

[The frame](GLCTorusFrame.lean) identifies the Kähler module of
k[ℤⁿ] with n copies of the group ring. Its inverse sums the multiples
of the coordinate dlogs and its coordinates come from Euler derivations.
[Monomial pullback](GLCTorusMonomial.lean) acts by the integral
character matrix, with scalar extension on the coefficients.

[The edge maps](GLCTorusFaces.lean) give the projections, multiplication
and insertion of the unit on the coordinate rings. In every characteristic
the invariant one-forms embed as a cosimplicial subobject of the Kähler
one-forms. In arity two the comparison along the group ring isomorphism
recovers the earlier Laurent pair.

[The signed Koszul calculation](GLCTorusKoszul.lean) uses exterior
powers of the logarithmic coordinate span over k. For [finite Laurent
sums](GLCTorusExterior.lean) the differential wedges each coefficient
on the left by its weight. It agrees with the universal derivation on
functions and satisfies the graded Leibniz rule on homogeneous monomials.
In characteristic zero a choice of contracting coordinate at each
nonzero weight gives a homotopy to the weight-zero summand. Every closed
one-form thus has a unique invariant representative modulo boundaries.

### Exterior powers and the cosimplicial Laurent de Rham complex

[The algebra comparison](GLCTorusWedge.lean) uses the universal
property of the exterior algebra over k[ℤⁿ]. It sends a Kähler
one-form to its logarithmic coefficients and multiplies finite Laurent
sums by convolution with wedge product. Its inverse sends constant
covectors to the corresponding sums of coordinate dlogs. The comparison
[restricts in each degree](GLCTorusGraded.lean) to a linear equivalence
over the group ring.

[Monomial pullbacks](GLCTorusPull.lean) send a wedge of Kähler
one-forms to the wedge of their actual pullbacks. They satisfy identity
and composition strictly. [Exterior differentiation](GLCTorusDeRham.lean)
commutes with them, extends the universal derivation, squares to zero
and satisfies the graded Leibniz rule.

[The two cosimplicial cochain complexes](GLCTorusNerve.lean) use,
respectively, exterior powers of the logarithmic coordinate span with
zero differential and the Kähler exterior powers with this differential.
The inclusion is natural. In characteristic zero it is an
[objectwise homotopy equivalence](GLCTorusRetraction.lean), hence a
quasi-isomorphism at every simplex. The projection to weight zero and
the contracting homotopy are used objectwise.

### Normalized first-quadrant totals

[Normalization](GLCTorusProjector.lean) splits the finite Dold–Kan
projector in each arity. Its fixed maps are precisely those killed by
all codegeneracies. The natural retract preserves column quasi-isomorphisms.
The [total complex](GLCTorusTotal.lean) uses the finite diagonal p+q=n
in degree n and differential δ + (−1)ᵖd.

For the [comparison](GLCTorusComparison.lean) in characteristic zero,
first work on the unnormalized totals. With signed column contraction h,
T = 1 − hD − Dh commutes with D and fixes the inclusion. Modulo the
image it lowers the vertical bound. On degree n the iterate T^(n+1)
[stabilizes in the image](GLCTorusStabilization.lean). Telescoping gives
a [homotopy equivalence](GLCTorusHomotopy.lean). The normalized total
inclusion is a quasi-isomorphism by retract. This argument needs no
cosimplicial naturality of the column contractions.

[Only diagonal invariant terms survive](GLCTorusEven.lean).
The Laurent total has zero odd cohomology and one copy of the field
in degree 2n via [determinant coordinates](GLCTorusTop.lean).
[Coordinatewise squaring](GLCTorusScaling.lean) acts there by 2^n.
The [canonical lifts](GLCTorusRepresentatives.lean) are cycles mapping
to the given classes. On their top wedges the [Alexander–Whitney
product](GLCTorusSigned.lean) pulls back along the two actual interval
cuts and wedges with sign (−1)^(mn). Thus the degree-two generator
squares to minus the ordered degree-four generator. The following
calculation extends this formula to arbitrary representatives.

### Alexander–Whitney multiplication on the normalized Laurent total

For bidegrees (p,q) and (r,s) pull the first form to the front p edges
and the second to the last r edges. Wedge them with sign (−1)^(qr).
[The two component identities](GLCTorusBlock.lean) use the alternating
coface formula and the exterior derivative on actual Laurent forms.
[Summing over finite diagonals](GLCTorusMix.lean) gives the
[graded Leibniz rule](GLCTorusDiagonal.lean) with sign (−1)^(p+q).
The [product is already normalized](GLCTorusUnprojected.lean) since
each repeated vertex degenerates at least one of the two cuts.

[Either factor may change by a coboundary](GLCTorusBoundary.lean).
The [pairing on homology](GLCTorusDescent.lean) is independent of
representatives, by exactness at cycles. In characteristic zero the
[canonical product formula](GLCTorusEvenProduct.lean) thus computes
every even pairing, and the odd groups vanish.

The [graded algebra](GLCTorusPolynomial.lean) uses the finite direct
sum of the actual even groups. Give the polynomial variable X total
degree two. It corresponds to the ordered one-edge dlog class.
Its nth power is the ordered n-edge class times (−1)^(n(n−1)/2),
the [same orientation](GLCTorusOrientation.lean) that intertwines
Yoneda multiplication in the exterior augmentation model. The ring
structure transported via these linear coordinates agrees with
[finite sums of arbitrary cycle products](GLCTorusAssembly.lean).
[The comparison for arbitrary degrees](GLCTorusAllDegrees.lean) also handles
odd inputs whose product lies in even degree. The unit has representative
1 in arity zero.
[Changing a generator lift](GLCTorusChangedLift.lean) by the nonzero
total boundary of the one-edge Laurent function X−1 still gives the
negative ordered degree-four class on multiplication by the original
lift. This is a calculation in this cosimplicial de Rham model.
Comparison with stack hypercohomology remains open.

## Restriction above a finite subset

`GLCApexCutFinal` specializes the reflective inclusion theorem to the
full subposet of finite subsets containing a fixed finite set. For an
arbitrary coherent diagram in a quasicategory, restriction of the
join-defined cocone category lifts against every monic parameter map
and induces boundary lifts on outgoing right mapping spaces. It detects
and preserves colimit vertices. A given colimit cocone on the upper
interval lifts with its whole restriction and apex fixed. Preservation
by a simplicial map between quasicategories transfers from the upper
interval to the full diagram. No reversibility or countability is required.

`GLCApexCutRational` tests a rank-two projection before the cut and
the inclusion of a contractible summand afterward. The inverse composite
minus the identity reads −1 on the disk. The test lifts an actual
colimit cocone for the restricted diagram. General preservation without
the restricted preservation hypothesis is outside this result.

## Absolute colimits beyond a reversible cut

In `GLCApexCutField`, let a coherent diagram of field complexes be indexed
by finite subsets of any type in the field universe. Fix a finite subset
s and assume every comparison from s to a superset admits two inverse
triangles. Theorem `ApexCut.field_test` detects initiality in the full
join cocone category by that same inverse-triangle test on the single
leg at s. Such a colimit exists and every such colimit is preserved by
every simplicial map to a quasicategory in the nerve universe, including
mapping out of any field complex.

The least-vertex prism in `GLCApexCutSweep` transports the marked leg
through the actual mixed triangles. The terminal test on finite principal
charts and the relative filling operations of ApexFill then give
initiality after mapping. This implication works in any quasicategory
with that leg marked. The converse and existence here use the field
model and the ordinary colimit of the actual cohomology legs.
`GLCApexCutAbsolute` checks the signed rational projection and disk
example. The projection prevents moving the cut to the empty set.
The argument only applies under the stated reversibility assumption.

### Strict diagrams and full coherent Kan-space cocones

In `GLCFoundations.Spaces.Resolution`, `filtered` promotes a strict
cocone of a small ordinary filtered diagram of Kan complexes to a
colimiting join cocone whenever its underlying simplicial sets give an
ordinary colimit. It uses a final diagram of finite subsets, a
replacement by subcomplexes with exact intersections, and two marked
rows comparing full cocones. The maps of the original diagram can
identify distinct simplices.

`ordinary` and `outgoing` apply this to the ordinary simplicial mapping
colimit. `relative` extends a prescribed outgoing family from any
simplicial subcomplex of parameters. `perfect` discharges
`RightExact.residual_iff` for every colimiting coherent cocone over a
strict diagram of field complexes and every source with bounded
finite-dimensional cohomology. The input indexing category is ordinary
and small in the field universe. The arbitrary homotopy-coherent
diagram case remains open.

### Naturality of Laurent augmentation Tor in the coefficient module

`GLCSpectralCoeffMaps` computes the actual Mathlib first-slot morphisms in degrees one and zero under the existing kernel and cokernel isomorphisms. The proof uses the chosen second-slot resolution and the naturality of the right unitor, not a new balanced-Tor assumption. For the rational Jordan module with z acting as 1+epsilon, the inclusion of the trivial coefficient into the odd line is nonzero on Tor1 and zero on Tor0; the projection to the trivial coefficient has the opposite behavior. This is a first-slot morphism comparison, not a general derived base-change or exact-sequence connecting-map theorem.

### Conormal Tor for arbitrary ideals

`GLCIdealResolution` splices a projective resolution of the left term of a short exact module sequence onto a projective middle term using Mathlib’s `ChainComplex.augment`. For every ideal I of a commutative ring R, it computes actual Mathlib Tor1 of R/I with itself as Mathlib’s `Ideal.Cotangent I` (I/I²), using right exactness of tensor instead of a multivariable Koszul resolution or regularity. The class of 1 tensor x for a lift x in degree zero of the ideal resolution maps to the cotangent class of its augmentation. Checks include a contractible resolution of the zero ideal whose incoming tensor differential is nonzero but whose Tor1 vanishes, and the nonregular dual-number ideal (epsilon), whose actual Tor1 and normalized epsilon class are nonzero. Higher Tor, multiplication and ring-substitution naturality are not asserted.

### Mixed quotient Tor and fixed-ring conormal transition maps

`GLCIdealMixed` computes actual Mathlib Tor1(M,R/I) as M tensor I whenever I annihilates M. The proof normalizes pure tensor classes using the existing splice and proves naturality in coefficient morphisms. For I≤J it also proves resolved-slot naturality using a projective lift of I→J extended by the identity at the free degree-zero term. Combining the two actual functor maps proves that the diagonal quotient transition R/I→R/J sends the conormal class of i to that of i in J/J², in the fixed ambient ring R. The polynomial checks distinguish the zero transition from (X²) to (X) from the nonzero transition from (X³) to (X²), including the literal image of the X³ class. No semilinear ring substitution, higher Tor, or completion theorem is claimed.

### Arbitrary coefficients and intersection/product Tor formula

`GLCIdealKernel` retains the outgoing differential in the splice and uses right homology data. For arbitrary M, actual Tor1(M,R/I) is the kernel of M tensor I → M, with multiplication on pure tensors. Both coefficient and resolved quotient morphisms are checked. Actual Tor0 is M/IM; the resulting injection, multiplication and quotient map are exact, with the last map epi. For every pair I,J, with no containment, actual Tor1(R/J,R/I) is the intersection I∩J modulo IJ pulled back to the intersection, via the quotient-action kernel. Comaximal ideals give zero. Polynomial regressions distinguish free coefficients (nonzero tensor but zero Tor1) from R/(X²) for I=(X), whose outgoing multiplication is nonzero but whose actual Tor1 is also nonzero. No conclusion about higher Tor or changing ambient rings.

### Dimension shifting and genuinely nonzero higher Tor

`GLCIdealShift` identifies actual Mathlib Tor(n+2)(M,R/I) with Tor(n+1)(M,I) for every coefficient and ideal, for all n≥0. The positive-degree homology windows of the projective splice are isomorphic, yielding naturality in coefficient maps and fixed-ring ideal transitions and independence of the chosen ideal resolution. For projective ideals (in particular principal ideals generated by non-zero-divisors) higher Tor vanishes; polynomial X supplies a control. For the nonregular dual-number ideal (epsilon), multiplication by epsilon identifies its residue quotient with the ideal. The same shift then identifies every positive Tor of the residue with Tor1 and proves nonzero actual Tor in every positive degree, including degrees 2 and 5. These are module isomorphisms, not a multiplicative or derived-stack comparison.

### Finite torus conormal character frame and non-diagonal shear

`GLCTorusConormal` constructs the augmentation of the existing finite Laurent character algebra, proves the additive character class identity modulo the square of its ideal, and gives a full coefficient-field conormal basis in every finite arity. The split conormal comparison sends these classes to the logarithmic differential frame; Euler coordinates read their integer weights. Any additive weight homomorphism acts through its explicit matrix on every conormal class. Actual Tor1 character classes via the checked ideal comparison have these coordinates. The two-axis shear and inverse are checked over the rationals, including the off-diagonal +1 and inverse −1. This establishes conormal and logarithmic functoriality, not agreement with an independently induced semilinear Tor map.

### Semilinear change of rings on actual conormal Tor

`GLCIdealChange` constructs the actual degree-one Tor map for any ring homomorphism f:R→S carrying I into J. Projectivity of only the source ideal-resolution terms gives the two required lifts into the restricted target. The termwise reduction `(R/I) ⊗ X ≃ X/IX` transports the semilinear lifts; their incoming differential square is checked on every class, and the outgoing degree-one maps are zero. The map descends from the actual tensored splice cokernel, without using a conjugation through the conormal comparison to define it. The normalized image is [i]↦[f(i)] in J/J². The proof checks independence of the lifts and both resolutions, composition and agreement with the existing actual fixed-ring diagonal maps. For algebra maps the induced map agrees on all classes with Mathlib's `Ideal.mapCotangent`. In every finite torus arity the entire Tor1 action reads the previously computed weight matrix. Rational controls include the shear and inverse, and the noninvertible substitution x↦x², y↦1 whose first-axis coefficient is 2 and whose second-axis Tor class vanishes. No flatness or invertibility is assumed. This is the degree-one module comparison; higher multiplicative Tor and derived-stack geometry remain open.

### Actual rank-two torus augmentation resolution and the top Tor class

`GLCTorusTwoResolution` computes the augmentation ideal of the existing rank-two character algebra as (u,v) with u=x−1 and v=y−1. The kernel of specialization x=1 is precisely (u), proved using the subgroup of weights whose characters are one modulo the ideal and finite Laurent sums; v remains regular modulo (u), since the specialization fixes v and the character algebra is a domain. The oriented syzygy c↦(−vc,uc) is injective and gives the entire kernel of (a,b)↦ua+vb, which surjects onto the augmentation ideal. A general two-projective-term constructor then gives its checked projective resolution. Dimension shifting through the existing splice computes actual Mathlib Tor₂ as the residue module, whose ring is canonically the coefficient field, and proves every degree above two vanishes. The pure top tensor 1⊗1 maps to the normalized nonzero actual Tor₂ class and reads 1 under the comparison. Rational regression checks this class and vanishing in degree three. This is a rank-two graded module computation, not an all-arity Koszul resolution, determinant action, exterior multiplication or derived-stack equivalence.

### Determinant action on actual rank-two top Tor

`GLCTorusTwoDeterminant` chooses columns of a matrix B expressing the images of the augmentation generators u,v under an arbitrary ideal-preserving ring endomorphism. It constructs the semilinear generator and syzygy lifts using B and det(B), verifies the signed incoming chain square and augmentation, and reduces the two-term chain window with the established tensor reduction. The map on actual Tor₂ is induced by Mathlib's short-complex homologyMap on this reduced window, not defined by conjugating a conormal map. The independent target comparison uses both zero differentials to identify the restricted homology with its middle term. The normalized top tensor maps to the residue of det(B), and the result on every actual class is independent of the chosen columns by exactness of the signed syzygy. For every rank-two character homomorphism the residue coefficients are precisely its two coordinate columns, so the top class reads the determinant of the character matrix. Rational shear and inversion give +1 and −1; the noninvertible x↦x²,y↦1 kills the top class while preserving a nonzero degree-one class. This is a degree-two module action for the checked free resolution; no general multiplicative Tor, arbitrary-arity Koszul, or derived-stack comparison is asserted.

### Regular coordinate sequences in arbitrary finite-rank split tori

`GLCTorusRegularCoordinates` proves that the ideal of any subset S of the Laurent coordinate equations is the exact kernel of specialization that erases those character coordinates. The proof uses the subgroup of weights whose characters are one modulo the ideal, the integral weight decomposition, and finite Laurent sums. Specializations are idempotent and compose by union. The actual quotient ring is isomorphic to the Laurent character algebra on the complementary coordinate subtype, with explicit projection and zero-extension section; hence it is a domain. Every fresh coordinate is a non-zero-divisor in this quotient, and every repeated coordinate is zero and fails regularity. The empty ideal and full augmentation ideal are identified. Using the pinned Mathlib regular-sequence interface, the list of coordinate equations is regular if and only if the index list has no duplicates, in every finite arity and every ordering. Rational controls include the order 2,0,1, a repeated-coordinate obstruction, two erased coordinates with a surviving regular third, and rank zero. This provides the regular-sequence input to a general Koszul resolution; no all-ranks higher or multiplicative Tor assertion yet.

### Projective resolution cone for quotient by a regular scalar

`GLCRegularQuotientResolution` constructs a genuine Mathlib projective resolution of M/rM from any projective resolution P of M when multiplication by r is regular on M. Its homological degree-zero term is P₀, its positive terms Pₙ×Pₙ₋₁, and its signed differential is (x,y)↦(d x+r y,−d y), with the degree-one differential d x+r y. Projectivity of products is shown by the two lifting properties. The proof checks the chain square, exactness in all degrees, and the actual quotient augmentation; regularity is equivalent to exactness of the first cone window. A resolution of length N becomes one of length at most N+1, implying the corresponding actual Mathlib Tor vanishes above that bound for every coefficient. If r annihilates the coefficient module and the previous reduced differentials vanish, the new reduced differentials also vanish on every tensor, and actual Tor in every degree identifies with the actual reduced terms, including the positive product decomposition. Rational/polynomial controls distinguish a nonzero coordinate equation annihilating the torus residue (not regular on it) from the regular polynomial coordinate with vanishing residue Tor₂. This is the reusable inductive step towards all-ranks Koszul resolutions, not yet the iterated construction or multiplicative comparison.

### Koszul iteration and actual Tor in every finite torus rank and degree

`GLCKoszulIteration` iterates the signed regular-quotient cone from the previous module along any weakly regular list on a resolved module, using the pinned Mathlib quotient-of-list equivalences and transporting only the augmentation. This is a genuine projective resolution of M/(list)M; a length-N starting resolution has length at most N plus the list length. If coefficients are killed by every list scalar and the starting reduced differential vanishes, each actual reduced differential stays zero, so every actual Mathlib Tor is identified with its reduced term. The actual tensor product and product decomposition give the binomial term formula by Pascal's identity. Starting with the ambient free rank-one resolution, a regular list of length m gives actual Tor in degree i as choose(m,i) copies of the coefficient module killed by the list. For split tori in arbitrary finite rank n, the checked coordinate regularity identifies the resulting augmentation resolution, with finite free terms of ranks choose(n,i), vanishing beyond n, and zero residue differentials. The actual augmentation Tor groups are choose(n,i) copies of the residue field (the quotient ring is independently identified with k), including nonzero top class read as 1 under the chosen binomial comparison and zero higher groups. Rank-three controls check three summands in degrees one and two, a nonzero degree-three class and degree-four vanishing; rank zero also checked. This is the iterated Koszul cone computation of the actual graded modules. It does not yet identify the multiplicative exterior algebra, compare the chosen orientation with the earlier rank-two generator, or construct general higher substitution maps.

`GLCKoszulExterior` constructs a degree-preserving linear comparison from the actual iterated regular-quotient cone resolution to the homogeneous components of Mathlib's exterior algebra over the ambient commutative ring, for any list of vectors whose values under a linear functional are weakly regular. Left contraction at the zero quadratic form is square-zero, lowers degree (and vanishes in degree zero), and satisfies the graded Leibniz identity. The extension formula on positive cone terms is f(x)+v∧f(y), with the newest vector wedged on the left; the all-degree chain compatibility is proved directly from the signed cone differential. Recursively selected positions `Pick` in any list give actual term elements with normalized image equal to the corresponding reverse-ordered wedge word. The rank-two cone top maps to the reverse wedge; its negative has the old (-v,u) differential orientation. The rank-three top boundary has all three alternating signs. The Laurent coordinate functional takes each standard basis vector to its actual augmentation equation, and the resulting actual regular-list comparison is checked for every finite torus rank. These are chain-level maps and orientation identities; termwise bijectivity, the comparison of the earlier actual Tor top classes, actual multiplicative Tor, and all-rank higher substitution maps remain separate.

`GLCExteriorSplit` proves the actual exterior-algebra direct product decomposition associated to a split vector v and dual p with p(v)=1, over any commutative ring. Projection q(w)=w-p(w)v induces x↦x-v∧D_p x, proved on the whole exterior algebra, and contraction is natural under arbitrary linear maps and preserves the indicated degree shifts. The explicit mutually inverse linear read and assembly maps use the actual exterior algebra of ker(p), giving unique skip/take decomposition, with homogeneous degree i+1 split into degrees i+1 and i of the complement and degree zero identified with degree zero of the complement. For any second functional, contraction in these coordinates is the actual signed cone differential (D a+l(v)b,-D b), with l restricted to the kernel. With standard basis in Fin(n+1)→R, the kernel of the last coordinate is explicitly linearly equivalent to Fin n→R, giving the recursive graded exterior-power isomorphism for every finite rank, including degree zero. A nonzero rational two-axis reverse wedge is read with the opposite sign. These isomorphisms are exterior-side splittings; identifying the previous actual iterated projective resolution comparison as termwise invertible and the multiplicative actual Tor remain separate.

`GLCExteriorComplex` constructs the actual Mathlib chain complex of homogeneous exterior powers with contraction differential, square zero, naturality under linear equivalences, degree-zero scalar isomorphism and rank-zero single complex. Its explicit signed cone construction is functorial under chain isomorphisms and literally equals the previous regular quotient resolution cone on a projective resolution. The exterior splitting gives an actual chain isomorphism from the lower-rank signed cone in every degree, including degree zero. Restriction of the coordinate functional along the last-axis kernel gives the prefix functional with the exact prefix list of scalars. The weakly regular append criterion and actual quotient-of-quotient equivalence inductively transport the verified cone resolutions to genuine Mathlib projective resolutions whose complexes are literally the exterior contraction complexes. Consequently every weakly regular coordinate list over an arbitrary commutative ring has this exterior projective resolution, including the actual Laurent augmentation residue in every finite torus rank. Rank zero and rank three controls check that the resolved object and complex are the actual ones; the rank-two chain isomorphism is tested separately. This constructs the exterior DG complex and its projective-resolution property; the multiplicative derived-tensor/Tor comparison, augmentation multiplicativity and higher substitution functoriality remain separate.

`GLCExteriorReduction` proves directly by homogeneous-power induction that for any coefficient module B killed by every value of the contraction functional l, every pure tensor of a contracted homogeneous exterior element vanishes, in the actual tensor of the homogeneous component. The coefficient need not be flat or free. Hence the actual tensor-complex differential is zero; the converse holds already in degree one, by testing a generator times the degree-zero scalar. Actual reduced homology is naturally isomorphic to its term, and for a genuine projective resolution the actual derived Tor readout is natural with respect to all killed-coefficient morphisms (via the actual Mathlib map on Tor). For the finite-rank Laurent augmentation all functional values belong to the augmentation ideal and kill the residue; the actual Tor groups identify with the tensor of the residue and each actual homogeneous exterior-power module, including degree zero canonically identified with the residue. All-degree reduction, a negative nonkilled rational control, rank-three degree-two tensor, and the negative-identity coefficient naturality test are checked. This verifies the underlying graded modules and coefficient maps of actual Tor through the actual exterior projective resolution; it does not yet identify canonical multiplicative Tor or arbitrary changes of the Laurent coordinates.

`GLCExteriorBaseChange` proves an actual algebra equivalence S⊗[R]ExteriorAlgebra R V ≃ ExteriorAlgebra S (S⊗[R]V) for arbitrary commutative R-algebra S, without flatness or freeness. Its forward and backward maps are constructed by the exterior and tensor universal properties, normalized on pure tensor generators, with square-zero and anticommutation checked by actual tensor induction. The exterior grading gives a split inclusion for each homogeneous component; forward maps each extended homogeneous component into the new homogeneous component, and backward lands in the image of its actual extended inclusion. This proves the actual degreewise linear base-change equivalences, literally restrictions of the algebra equivalence. A modeled product on the homogeneous tensor modules agrees with ambient multiplication, with pure tensor formula, associativity, units, odd-generator anticommutation and square-zero; no canonical derived multiplication is inferred. The finite coordinate tensor equivalence and explicit scalar-restriction isomorphism identify actual Mathlib augmentation Tor in each degree with the actual exterior power over the actual residue ring. Nonflat Z→Z/3 base change, generator multiplication/signs, and actual rank-three degree-two Tor are regression tested. The remaining multiplicative comparison is compatibility of this explicit exterior model with canonical derived tensor multiplication and its augmentation; arbitrary higher Laurent substitution maps are also separate.

`GLCExteriorAugmentation` constructs the canonical algebra augmentation Λ_R(V)→R/I, killing every generator and hence all positive degrees, restricting to quotient on scalars and killing all contractions when functional values lie in I. The actual degree-zero chain augmentation is surjective and exact whenever I is the image of the functional; this first-window result does not require regularity. For finite coordinate lists the image ideal equals the ideal generated by the coordinate values by an explicit coordinate expansion. With weak regularity, the previously checked exterior projective complex has positive exactness and degreewise projectivity; the explicit algebra augmentation is now the actual quasi-isomorphism of a genuine Mathlib projective resolution. In particular the actual Laurent residue projective resolution has canonical augmentation evaluating scalar words as their actual quotient, with unit 1. The actual Mathlib Tor modules can be read through this canonically augmented exterior resolution, and the explicit modeled wedge product is transported to them, with pure tensor formula, associative typed reindexing, left/right units, odd generators square-zero and anticommuting. An actual normalized degree-one Tor class is nonzero for each coordinate. Rank-three scalar and associativity, rank-two nonzero generator and sign/zero-square controls are checked. This completes the explicit augmented exterior DG resolution model; the product is constructed through that resolution, not an asserted comparison with an independent canonical derived multiplication in Mathlib. Higher substitution maps and the general GLC spectral stack remain separate.

### Homotopy uniqueness from projective sources

`GLCProjectiveHomotopy` generalizes Mathlib's projective-resolution comparison recursion:
in any abelian category, two chain maps from a nonnegative termwise projective chain complex
to an actual projective resolution are homotopic if their degree-zero augmented composites
agree. The source need not itself resolve any object; a rational two-term zero-differential
source has nonzero positive homology and admits a nonzero null-homotopic map, with a provably
nonzero degree-zero homotopy component. Any additive functor that kills the differentials
on both complexes sends the compared maps to equal chain maps, including residue reduction
of the canonical exterior resolution. This establishes the uniqueness step needed for a
projective tensor-total source, not its projectivity, wedge chain map, or a comparison
with an independently defined derived multiplication.

### Ordinary curvature on standard binary Proj

`GLCProjectiveStandardCurvature` proves integrability of ordinary relative connections
on actual standard binary Proj over any field, with no horizontal trivialization, no rank
restriction, and no characteristic-zero assumption. The public signed polynomial formula
gives the coordinate differential as a basis on each chart subopen. Its actual module
exterior square there is zero, and all alternating bilinear sheaf pairings vanish by
separatedness. The zero sheaf represents the exterior square for the stated alternating
universal property. For the given representing tensor pairings, the degree-one extension
of the covariant derivative exists uniquely, satisfies the forms-first signed rule
dα ⊗ s − α ∧ ∇s, and its composite with the original connection is zero as a map
of additive sheaves. Regressions include the existing unframed line category, nonconstant
gauge and inverse signs over Q, and the zero exterior square over the field Z/2.
This identifies curvature in the ordinary relative sheaf interface; not families, a moduli
stack, or the derived de Rham local-system category.

### Signed contraction of the two-chart de Rham model

`GLCProjectiveDeRhamContraction` uses the actual two-chart section rings and previously
verified signed total differential to construct a Mathlib cochain homotopy equivalence over
any field with the zero-differential complex having a copy of the field in degrees 0 and 2
and zero elsewhere. The degree-zero projection reads the zero-chart constant coefficient;
the normalized linear function lift is unique. The degree-two projection is residue and
the inclusion is dlog of residue 1. The form difference is inverted on its actual image.
The three homotopy equations are proved, including the negative chart derivative in the
degree-one equation, as are normalization and square-zero of the homotopy. The inclusion
followed by projection is strictly the identity, and projection followed by inclusion is
homotopic to the identity in the actual Mathlib complex. The rational X² test gives +2X
on the chart lift and −2X on the degree-two homotopy contribution, and proves opposite
signs are distinct. This preserves the degree-two class, not merely the ordinary rank-one
connection classification. No identification of this total model with derived globals
on standard Proj, or with the tangent of actual derived LocSys, is inferred here.

### Semilinear exterior Koszul chain maps

`GLCExteriorSubstitution` extends a semilinear vector map along an arbitrary commutative
ring algebra map to the actual exterior algebra, preserving every homogeneous degree.
If the coordinate functional square commutes, the contraction commutes on every exterior
element, with the signed insertion rule; the resulting degree maps are a genuine chain
map to the restriction of scalars of the target. The quotient augmentation square and
actual residue-tensor chain map are verified without flatness hypotheses. Arbitrary
rectangular columns lifting the images of coordinate values exist when the source ideal
maps into the target and both coordinate functionals have the stated ideal images.
For any character-lattice homomorphism between finite split tori this constructs an actual
map of canonical exterior projective resolutions and their residue-reduced complexes;
using the latter's zero-differential identification gives a map on actual Mathlib Tor
in every degree, with the pure-tensor formula and zero above the target rank.
This is the map associated to the chosen exterior lift, not yet lift independence or
canonical multiplicative Tor functoriality. A separate exterior matrix regression has
columns (2,0), (0,-1), (1,1), giving top wedge coefficients -2,+2,+1, a nonzero top wedge,
and over F2 only the third survives. The identification of the chosen Laurent reduction
with this matrix is still open; an actual rank-three to rank-two character map is checked
to yield zero on Tor3.

### Independence of semilinear Koszul lifts

`GLCSemilinearHomotopy` proves that extension of scalars sends projective source terms
to projective terms, using the actual adjunction and the fact that restriction preserves
epimorphisms. Two semilinear chain maps to a target projective resolution with equal
degree-zero augmented composites transpose to maps from the extended source, which need
not be exact. The existing projective-source comparison gives a genuine homotopy;
restriction and the adjunction unit give a homotopy of the original semilinear maps.
If both residue reductions kill their differentials, reducing each component yields
strict equality in every degree, by evaluating the homotopy equation on the tensor of
one with a source element. This works for arbitrary source and target ideals with
the source ideal mapped into the target, without flatness or equality of the extended
ideal and target ideal. Canonical regular exterior resolutions satisfy these hypotheses:
the augmentation square and zero reduced differential give independence for arbitrary
functional-compatible exterior lifts. In particular the actual all-rank Tor map of
a character-lattice map is independent of the compatible exterior lift. The rank-two
regression changes the first column by a nonzero syzygy; the actual degree-one exterior
maps differ before reduction, yet all their reduced degrees agree. The identification
of the resulting reduced columns with the conormal matrix and comparison with an
independent canonical derived multiplication remain separate.

### Exterior multiplication on the actual tensor complex

`GLCExteriorTensorProduct` uses pinned Mathlib's nonnegative homological tensor total
complex directly. Wedge is bilinear on actual homogeneous powers and descends from the
coproduct of all bidegree summands. The two actual total differential contributions
read as contraction of the first factor times the second, and the contraction of the
second multiplied by the first with the sign of its degree. The signed Leibniz rule gives
a genuine chain map from the tensor complex to the exterior Koszul complex. Terms of the
tensor of any two termwise projective complexes of modules are projective by the universal
coproduct property and projectivity of tensor products of projective modules; the tensor
source need not itself be a resolution. Wedge lifts ordinary quotient multiplication in
degree zero under the canonical exterior augmentation. Any other chain map from that
same tensor complex lifting quotient multiplication is homotopic to wedge. After any
coefficient tensor functor those maps induce equal homology maps. A distinct-lift
control scales wedge by 1+r with a nonzero ideal element r; this differs as a chain map
yet gives the same augmentation and homology map. Verified for the rank-one Laurent
coordinate equation, with the odd second-differential sign checked separately.
A general construction on arbitrary projective resolutions, comparison of the induced
pairing with the published reduced exterior product via the tensor-basechange comparison,
and an independently defined monoidal derived tensor product remain separate.


`GLCProjectiveRGammaHomeomorph` gives a reusable pointwise derived-sections
comparison for any homeomorphic direct image of complexes of abelian sheaves,
where the source complex admits a specified quasi-isomorphism to a nonnegative
termwise Γ-acyclic replacement. The direct image functor is an equivalence
and transports the injective model, including its quasi-isomorphism and
lower bound. Global sections after direct image agree with global sections
on the source; the universal comparison along the actual localization
preserves the unit at the identity. Applying this to the scheme isomorphism
from the glued projective line to the actual standard binary Proj transports
the previously verified signed ordinary complex and its two-mode readout
to Proj, with the localization unit and nonzero logarithmic residue class
of trace one. The rational regression checks trace one and trace minus one.
This concerns the transported complex of abelian sheaves; a chain
identification with the independently constructed standard-Proj ordinary
differential, a k-linear derived comparison, and a derived LocSys
interpretation remain separate.


`GLCFaithfullyFlatComplex` is the first derived affine descent bridge: take
the actual scalar extension underlying the existing ordinary Amitsur coaction
and prove exactness for flat scalar extension. Preservation of the kernel
and cokernel is proved using exact sequences and their mono/epi conditions,
giving Mathlib's PreservesHomology and preservation of quasi-isomorphisms
for unbounded integer-indexed cochain complexes. Faithfully flat extension
also reflects exactness, isomorphisms and quasi-isomorphisms. The induced
actual functor on the ordinary derived localization is conservative on
every arrow, not just strict chain maps; use the essential surjectivity
of the localization on arrow categories and the homotopy quotient to
represent arbitrary arrows up to isomorphism. A natural isomorphism on
tensor generators compares the Amitsur extension with pinned Mathlib's
ModuleCat.extendScalars; it induces an isomorphism of their derived
functors. The integer doubling map is not invertible, becomes invertible
after extension to the rationals, and becomes zero mod two; faithful
flatness cannot be silently omitted. The full signed Amitsur totalization
comparison and homotopy-coherent effectivity are further milestones, not
consequences asserted here.


`GLCAmitsurAllDegrees` constructs the entire augmented horizontal Amitsur
row of a module under a commutative algebra map, with the input in degree
zero. Its right-associated iterated tensor terms have the signed insertion
differential, given recursively by the outer insertion minus the tensor of
the preceding differential. The square vanishes in every degree. After
tensoring by the cover, multiplication of the first two factors is the
actual contracting homotopy to zero, including the augmentation degree;
no flatness is needed for this contraction. Faithful flatness reflects
exactness to the original augmented row, yielding an acyclic actual
Mathlib nonnegative cochain complex. The differential and contraction are
natural in the module, and the augmented row defines a functor with strict
identity and composition. The rational split algebra test reads the
degree-two differential on two identical coordinate idempotents: the outer
insertions read zero, the middle insertion reads minus one. This checks the
horizontal input to the next bounded-below signed total construction;
no assertion of an infinity-categorical totalization or coherent effectivity
is made here.


`GLCAmitsurTotal` constructs the actual finite-diagonal Mathlib total of
the functorial augmented Amitsur row on an arbitrary nonnegative cochain
complex. The horizontal degree indexes all augmented tensor terms, with
no truncation in that degree. The total differential on a summand is
the signed insertions horizontally and (-1)^p times the original
cochain differential vertically. After tensoring by the cover, preservation
of the coproducts gives the actual summand universal property. Descend
the first-two-factor multiplication on each summand, lowering its
horizontal degree, to define a genuine contracting homotopy of that
tensor-extended total. The two vertical cross terms cancel by naturality
and opposite parity; the horizontal contraction gives the identity,
including the original degree-zero term. Faithful flatness then reflects
acyclicity of the augmented total. The rational test reads the negative
vertical differential in odd horizontal degree, where the chosen
vertical map is nonzero. These are actual nonnegative complexes and
totals, not merely algebraic arrays. Comparison of the augmented total
with the cone of the map to the nonaugmented total, its actual augmentation
quasi-isomorphism, the unbounded product total, and coherent descent remain
separate.

### Nonnegative Amitsur augmentation quasi-isomorphism

`GLCAmitsurAugmentation.lean` constructs the map from a nonnegative
cochain complex into the actual nonaugmented Amitsur total. The
augmented total splits degreewise into the original column and the
remaining diagonal, with the latter reindexed and rescaled by the parity
of its horizontal degree. The two signed differential formulas give
an explicit cycle-and-boundary proof of the augmentation
quasi-isomorphism for every faithfully flat algebra. In degree zero,
there is no preceding tail summand. Rational regressions check the
odd-column sign and nonvanishing of the unit and of its induced map on
a nonzero cohomology class. This is not yet an identification with a
derived limit or a proof of coherent derived descent.

### First-quadrant coordinates and the column-zero edge

`GLCFirstQuadrantCoordinates.lean` gives projections to every
finite-diagonal summand of the actual signed Mathlib total, with their
sum recovering the identity. It computes the interior and bottom
differential coordinates, and identifies the left projection as a
chain map. The induced cohomology map factors through the actual
kernel of the first horizontal map on vertical cohomology. A rational
test combines two nonzero incoming terms and detects their relative
sign. This is the edge map and kernel factorization, not yet the
isomorphism deduced from exactness in positive columns.

### Exact positive columns give the edge isomorphism

`GLCFirstQuadrantElimination.lean` proves that when each vertical
cohomology row is exact in positive columns, the actual column-zero
edge map is an isomorphism onto the kernel of the first horizontal
cohomology map. Leading-column elimination chooses a vertically
closed horizontal preimage and a signed vertical primitive; the
support control is used to lift the edge class without changing its
column-zero representative. Both the bottom row and the final
finite-diagonal endpoint are included. The result is a first-quadrant
edge theorem. Applying it to genuinely cartesian-up-to-quasi-isomorphism
semilinear diagrams, comparison with a derived limit, and coherent
descent are separate.

### Flat cofaces and the scalar-extension adjunction on cohomology

`GLCFlatCofaceHomology.lean` checks the actual Mathlib extension
and restriction isomorphisms for cohomology, including the unit
on individual cycle representatives. Applying cohomology to the
actual semilinear chain map and taking its adjoint agrees with the
extension comparison followed by the cohomology map of the given
adjoint coface. Consequently the adjoint coface on cohomology is an
isomorphism when the chain adjoint is a quasi-isomorphism, even when
it is not a chain isomorphism. An explicit two-term identity disk
over the rationals tests that distinction. This comparison does not
yet build the full coface diagram, prove flatness of all its maps,
or apply ordinary effectivity and identify the vertical rows.

### Actual Amitsur coface algebra maps

`GLCAmitsurCofaceAlgebra` defines the right-associated powers of a commutative
algebra over its base, beginning with the base ring itself. Its typed cofaces
insert a unit at a specified tensor position as actual algebra maps, and
`face_comm` proves the two-insertion identities for every valid pair of positions,
without flatness or a splitting. The rational product-algebra regression
reads the two insertions on the same pure tensor and obtains distinct values
(5 and −2). Flatness of these individual maps and the comparison of their
alternating sum with the module Amitsur differential are separate steps.

### Flat Amitsur cofaces and the signed differential

`GLCAmitsurCofaceFlat` transports the leftmost inserted factor to the
specified position by an actual algebra equivalence. Its source-stage linear
equivalence with the base-change tensor uses precisely the scalar action via
the coface. Consequently every coface is flat if the covering algebra is
flat over the base.

`GLCAmitsurSignedFaces` compares each coface tensored with an arbitrary
coefficient module against the corresponding recursive module map. The
alternating sum under that comparison is the existing augmented Amitsur
differential. The rational product-algebra example distinguishes 5 and −2
under the two cofaces and checks their signed difference 7. This does not
yet identify the cohomology rows of a general cartesian diagram or establish
coherent descent.

### Positive overlap coordinates and propagation of fixed classes

`GLCAmitsurNonemptyPowers` removes the trailing base factor from positive
Amitsur stages, starting with B and the ordinary double and triple tensor
products. The comparison commutes with every insertion. It identifies the
two overlap maps with Mathlib's inclusions and reads the three triple
coordinates on pure tensors.

`GLCAmitsurFixedPropagation` propagates the degree-zero equalizer maps
along every coface of a strict row. In the semilinear model it constructs
the actual stage-tensor comparison, proves termwise compatibility with
all cofaces and the signed differential, and shows that the higher
comparisons are iterated front base changes. Positive-column exactness
follows if the vertex comparison and the front relative maps are bijective.
Verifying these hypotheses for the cohomology of an arbitrary cartesian
diagram, and coherent or unbounded descent, are separate.

### Cartesian front maps and the ordinary counit

`GLCAmitsurFrontTensor` cancels relative scalar extension along the leading
coface to tensoring with the new factor over the original base.
`GLCAmitsurFrontCartesian` identifies the fixed-class front comparison with
Mathlib's actual extension/restriction adjoint in these coordinates.
Thus cartesian front cofaces give the required front bijections, and
positive-column exactness follows once the vertex comparison is bijective.

`GLCAmitsurCounitFromOverlap` derives the ordinary counit from
coassociativity and surjectivity of the opposite overlap map. Multiplication
after the opposite overlap factors through a surjective idempotent, hence
that endomorphism is the identity. Constructing those overlap maps and
proving the cartesian vertex comparison are separate steps.

### Strict cartesian Amitsur rows

`GLCAmitsurNormalizedCoassoc` identifies the middle and last overlap routes
in leading-factor coordinates and proves coassociativity of the normalized
opposite vertex map. `GLCAmitsurOppositeVertex` compares the actual opposite
adjunction with this map, constructs the ordinary descent datum, and
identifies its invariants with the degree-zero equalizer. Flat recovery
shows the vertex comparison is bijective. Under faithful flatness, front
cartesian adjoints and the opposite vertex adjoint imply positive-column
exactness of a strict row. This is not yet coherent or unbounded descent.

### The effective counit for strict nonnegative Amitsur descent

`GLCAmitsurCofaceCancellation` pairs the two halves of the double coface
sum without dividing by two. `GLCAmitsurCohomologyRows` forms the actual
first-quadrant bicomplex of a strict semilinear diagram and identifies
its vertical-cohomology rows with the earlier cartesian row construction.

`GLCAmitsurStageComplex` reconstructs complexes over their stage scalar
rings, with the actual scalar adjoints of the cofaces.
`GLCAmitsurStageCohomology` compares the cohomology adjoints under the
stage-linear cycle-class isomorphism and obtains the total edge
isomorphism from quasi-isomorphisms on the specified chain adjoints.
`GLCAmitsurEffectiveTotal` identifies the actual scalar-extension adjoint
of the total edge with ordinary vertex recovery on cohomology. Under
faithful flatness and the front and opposite-vertex chain quasi-isomorphism
hypotheses, this total counit is a quasi-isomorphism. The identity-cover
regression checks this conclusion with nonzero chain groups and tests
signed edge and non-edge summands. This is neither a coherent or
unbounded descent theorem nor a derived-limit identification.

### Functorial strict descent and the canonical unit

`GLCAmitsurTotalNaturality` makes the actual counit a natural transformation
on strict diagram morphisms. For strict cartesian diagrams it is a natural
isomorphism after any functor inverting the appropriate quasi-isomorphisms.

`GLCAmitsurCanonicalDiagram` constructs the canonical strict diagram of a
base complex. `GLCAmitsurCanonicalCartesian` identifies its genuine stage
change-of-rings adjoints with relative tensor cancellation. The bicomplex
comparison in `GLCAmitsurCanonicalUnit` identifies the unit with the checked
Amitsur augmentation. `GLCAmitsurCanonicalFunctor` proves naturality and
gives the localized unit. Regressions exercise the unit and counit on a
nontrivial split product cover, including a signed degree-one generator.
These are strict nonnegative constructions, not a coherent descent
equivalence or a derived-limit comparison.

### The ordinary cosimplicial Amitsur algebra

The positive tensor stages admit actual multiplication codegeneracies,
including their mixed identities with the unit-insertion cofaces.
The finite-slot universal property constructs algebra maps for arbitrary
functions of slots and proves identity and composition. This gives an
actual functor from Mathlib's simplex category to the stage algebras,
whose generators agree with the previously constructed cofaces and
codegeneracies. The split-cover regressions distinguish the two merge
positions and test a nontrivial composite. This is a strict algebra
diagram, not a statement about coherent derived descent.

### Strict total coordinate cones and the first overlap homotopy

The actual signed total edge's composite with the first horizontal
differential is chain-nullhomotopic, with its witness given by the
column-one coordinate; the column-two computation records the next
signed relation. Chain maps into the finite-diagonal total correspond
bijectively to families of coordinate maps satisfying the signed
recurrence. This is an ordinary chain-level universal property, not a
homotopy-limit universal property. The regressions check signed,
nonzero coordinates rather than just a zero diagram.

### Canonical cosimplicial complexes and the alternating total

The canonical construction has a genuine Mathlib cosimplicial codomain, all
simplex maps act by the previously checked tensor-slot maps, and all
coefficient maps commute with the simplex maps. The actual Mathlib alternating
coface bicomplex equals the signed canonical Amitsur bicomplex. On its
finite-diagonal total the canonical augmentation is a quasi-isomorphism under
faithful flatness. A split product-cover regression checks the transported
nonzero degree-one generator. This compares unnormalized ordinary complexes;
it is neither a derived-limit computation nor homotopy-coherent descent.

### Vertex detection and one-sided localization of strict descent

For strict cartesian diagrams over a faithfully flat cover, a map of totals
is a quasi-isomorphism exactly when the reconstructed semilinear vertex map
is. This follows from naturality of the vertex counit and detection by
faithfully flat scalar extension. The construction and totalization descend to
ordinary localizations; canonical construction followed by totalization is
naturally isomorphic to the identity on the base localization. No inverse
comparison on the diagram localization, or coherent descent, is asserted.

### Moore normalization and horizontal homotopies of signed totals

An actual horizontal homotopy between maps of first-quadrant bicomplexes
induces a homotopy of their finite-diagonal totals. The vertical terms
cancel because the horizontal degree drops by one; a regression checks
both nonzero opposite signs. Dualizing Mathlib's normalized Moore
complex and its homotopy equivalence gives normalized cochains.
The normalized Amitsur total is homotopy equivalent to the alternating
one and its augmentation is a quasi-isomorphism under faithful flatness.
This comparison is on ordinary signed complexes; it does not identify
the total with a derived or homotopy-coherent limit.

### Ordinary cosimplicial limits and zeroth cohomology

In any ordinary category the equalizer of the first two cofaces gives
the full cosimplicial limit: every simplex-map compatibility follows
from equality of all vertices via the edges starting at vertex zero.
In a preadditive category with homology this is the actual degree-zero
homology of Mathlib's alternating coface complex. A nontrivial split
cover regression distinguishes the two cofaces by a signed nonzero
coordinate difference. This identifies the ordinary limit, not its
higher right derived functors.

### Cofree coefficients and positive-degree acyclicity

Functions on maps to a fixed simplex give the actual right adjoint to
evaluation at that simplex in cosimplicial modules. Prepending vertex zero
gives an explicit degree-lowering operator for the actual alternating
coface complex. Its signed identities imply exactness in every positive
degree. The regression checks a nonzero signed coface difference.
This is an acyclicity input for derived limits, not yet a derived-limit
comparison: the effacement step and the comparison with derived functors
are separate.

### Effacement and injective alternating-coface acyclicity

Every cosimplicial module embeds in the pointwise product of cofree
diagrams on its evaluations. The identity simplex makes this a
monomorphism, and explicit coordinatewise primitives make the product
exact in all positive alternating degrees. Injective diagrams are
retracts of their effacements and therefore have the same positive
vanishing. The comparison with Mathlib's right derived functors and
the bounded-below total are still separate.


### Ordinary right-derived cosimplicial limits

For cosimplicial modules over a commutative ring, the actual Mathlib
right-derived limit functor in every nonnegative degree is naturally
isomorphic to homology of the actual alternating coface complex.
The proof applies alternating cofaces to an injective resolution.
Signed vertical elimination gives both quasi-isomorphisms into the same
total, using pointwise exactness on one side and injective coface
acyclicity on the other. The interchange is Mathlib's signed total flip.
Naturality uses maps of injective resolutions, not a functorial choice of
strict maps. Regressions retain a nonzero signed class in degree zero
and check positive degrees on cofree families. This computes ordinary
derived functors on cosimplicial modules, not a homotopy-coherent
descent equivalence or an unbounded totalization theorem.


### Signed first-quadrant totals preserve pointwise quasi-isomorphisms

The nonnegative shifted mapping cone is exact precisely when the
original map is a quasi-isomorphism. The actual signed total of column
cones is isomorphic to the corresponding cone of the actual total map:
the target component is multiplied by (-1)^p in horizontal degree p.
Columnwise acyclicity implies total acyclicity, including degree zero,
and the signed flip gives the same detection on rows. Consequently
pointwise quasi-isomorphisms of strict nonnegative cosimplicial complexes
induce quasi-isomorphisms of their actual alternating totals. The
regressions detect both a negative off-diagonal entry and the nonzero
odd-column interchange sign. No unbounded total or coherent descent
equivalence is asserted.


### Localized strict cosimplicial totals and limit-acyclic replacements

The signed alternating total induces an actual functor from the
ordinary localization at pointwise quasi-isomorphisms. For a supplied
pointwise quasi-isomorphic replacement with each term acyclic for
ordinary cosimplicial limits, the degreewise limit and the original
total are canonically compared in the target localization. This
comparison respects refinements of supplied replacements. No
existence of such replacements, equivalence with a higher categorical
limit, or unbounded totalization is claimed here.

### Functorial cofree replacement for strict nonnegative cosimplicial complexes

`GLCSimplexFunctorialReplacement` builds an additive resolution by iterating
the cokernel of the natural monomorphism into a cofree family. Resolving each
term and using the signed finite-diagonal total gives a functorial replacement
whose terms are acyclic for positive right-derived ordinary limits. Its
augmentation is a quasi-isomorphism at every simplex: evaluation commutes
with the signed total and identifies the map with the bottom-kernel
comparison. The registered rational example checks that the actual map
retains a nonzero coordinate with value −3.

`GLCCosimplicialFunctorialDerivedLimit` identifies, naturally in the input,
the localized signed coface total with the degreewise ordinary limit of this
explicit replacement. It applies to strict nonnegative cosimplicial
complexes; it is not a statement about unbounded totalizations or
homotopy-coherent descent.

### Flat coefficient change for ordinary derived cosimplicial limits

`GLCCosimplicialDerivedLimitChange` identifies the right-derived limit
in every degree after flat scalar extension with scalar extension after
the right-derived limit. The proof transports the identity-on-degrees
comparison of signed coface complexes through exact change of homology
and the ordinary derived-limit comparison. Neither faithful flatness
nor preservation of arbitrary products is required. The signed rational
example uses the actual degree-zero comparison for ℤ → ℚ.

### Strict Amitsur data on the injective simplex category

`GLCSimplexFaces` is the subcategory of simplex maps consisting of
injections. `GLCFaceWordNormal`, `GLCFaceWordComplement` and
`GLCFaceWordPresentation` prove that elementary coface words are
equivalent exactly when they induce the same injection, at the level of
the normalized omitted slots, so any system satisfying the coface
relations extends to an actual functor. The non-normal word (1, 0, 1)
omits slots (0, 1, 3) and selects vertex 2 in [3].

`GLCAmitsurFacesPresentation` applies this construction to every strict
Amitsur diagram and checks its equality with each original generating
coface. No extra flatness or whole-injection presentation is required.
This does not add degeneracies or assert homotopy-coherent descent.

### Signed linearized resolution of injective simplices

`GLCFaceRepresentable` linearizes the representable injection diagrams.
`GLCFacesAlternating` and `GLCFaceResolution` construct their signed
boundary and natural augmentation; `GLCFaceVertex` proves the
augmentation is a chain isomorphism at the vertex. The checked edge has
the coefficient −3 at its second endpoint, and the augmented coefficient
5 is preserved. `GLCSplitFaceWitness` distinguishes the two restrictions
of the split cover; `GLCEvaluationSign` records the signs for the upcoming
tensor evaluation. The whole-diagram recovery and descent comparison are
separate.

### Graded face evaluation and natural tensor augmentation

The nonnegative total and nonpositive simplex chains are extended to
integer grading and tensored using the actual Mathlib operation.
`GLCFaceCoordinateEvaluation` assembles signed graded evaluation on all
integer summands; the identity edge reads minus its original input.
`GLCFaceTensorAugment` constructs the natural augmentation and proves
it is an isomorphism at the vertex. `GLCEvaluationCancellation` and
`GLCFaceEvaluationSupport` handle signs and the only possible
negative-to-zero crossing. The face evaluation itself is still graded
in this tranche, not asserted to be a chain map.

### The signed tensor evaluation is a natural chain map

The differential formulas on actual tensor summands identify both
horizontal and vertical contributions, including the negative-to-zero
crossing. Given the stated column and differential compatibility
conditions, `GLCFaceEvaluationChain` and `GLCFaceEvaluationNaturality`
construct a natural chain map on the injective simplex category.
`GLCFaceCanonicalFits` verifies these conditions for the canonical
Amitsur input. The regression reads −1 on an actual rational edge.
This is a chain map before the stagewise scalar comparison and
localization; it is not a descent equivalence.

### The vertex comparison and pointwise simplex contraction

At [0], `GLCFaceVertexCompare` identifies the actual signed evaluation
with tensor augmentation followed by the signed total edge. For every
target ordinal, the normalized quotient of full representable simplex
chains by the degenerate generators is the injective face chain complex.
Prepending vertex zero gives a pointwise contraction that descends to
the quotient and proves its natural augmentation a pointwise homotopy
equivalence. The contraction itself is not claimed natural in the
target. The rational examples test a signed edge and a nonzero
degenerate simplex whose normalized image vanishes.

### Pointwise tensor homotopy equivalence and good truncation

The prepend-vertex contraction extends to integer grading, and tensoring
with the fixed total preserves its pointwise homotopy equivalence. The
comparison uses the signed flip of the actual Mathlib bicomplex total.
Good truncation then gives a natural pointwise quasi-isomorphic
replacement in nonnegative degrees, and transports the natural signed
evaluation across the same truncation. The rational cutoff test uses a
nonzero identity differential from degree −1 to degree zero, so the
good and brutal truncations do not agree there. Stagewise scalar
comparisons and localized strict recovery come next.

### Objectwise reverse recovery for strict Amitsur diagrams

For a strict nonnegative Cartesian Amitsur diagram with a compatible
all-injections presentation, the good-truncated signed middle admits a
stage-linear zigzag to the input and to its total followed by canonical
extension. The comparisons are quasi-isomorphisms at every stage: vertex
recovery and Cartesian propagation verify the two legs. The ordinary
localization gives an actual object isomorphism. The split rational
regression reads the comparison at stage 3 on a nontrivial identity
disk. Naturality in the input and the resulting categorical equivalence
are separate, as is homotopy-coherent descent.

### Naturality of strict ordinary localized recovery

The signed tensor evaluation and augmentation are natural in compatible
input maps. The two stage-linear comparisons remain natural after good
truncation and descend to the actual ordinary localization. For strict
maps between presented Cartesian inputs, generation by elementary faces
supplies the compatible map of all-injection presentations. The reverse
recovery does not depend on the chosen presentation, by naturality for
the identity. The rational regression uses a nonzero sign on an identity
disk and checks the actual localized naturality square. The passage to
an equivalence for all strict inputs is separate from this tranche,
and no coherent descent statement is made.

### Ordinary equivalence for strict nonnegative Amitsur descent

Every elementary strict diagram has a canonical all-injections
presentation. The natural reverse recovery isomorphism descends
through the ordinary localization independently of that presentation.
Combined with the canonical unit, this gives an actual ordinary
categorical equivalence between the base localization and the
ordinary localization of strict nonnegative Cartesian Amitsur data
for the faithfully flat cover.

Before localization, the relative middle functor preserves weak maps
and both strict natural comparison legs are objectwise weak
equivalences. The split rational regressions test the actual functors,
reverse counit, and both strict comparison legs at stage 3. This is
relative-category data and an ordinary equivalence, not an
∞-categorical strictification theorem or homotopy-coherent descent.

### Étale affine-chart coordinate changes for line connections

For a commutative base ring and an affine chart formally étale over its
polynomial line, `GLCCurveEtale` constructs the differential coordinate
frame and reads the derivative in that frame. On the principal open
where the Jacobian of a second coordinate is invertible, it proves
compatibility of the free-line connection d+ω with the new frame and
restriction. The rational quadratic example gives coefficients 7 in dX
and 7/3 in du at X=1, and detects the critical point at −1/2. This
concerns ordinary affine charts, not an atlas, global curve descent, or
derived local systems.

### Affine gluing of ordinary connections and horizontal maps

On a finite spanning principal cover of a commutative algebra, the
`GLCCurveModuleGlue` and `GLCCurveConnectionGlue` modules glue compatible
sections and ordinary connections on a prescribed module. For a supplied
finite-projective module, `GLCCurveProjectiveConnection` constructs the
reference connection from a finite free retract, so effective gluing
does not take a reference connection as an input. `GLCCurveHorizontalGlue`
glues compatible horizontal maps and detects horizontality on the cover.
No descent of the underlying module is asserted here, and integrability
and derived local systems are separate steps.

### Ordinary descent for finite-projective affine connections

`GLCCurveDescent.equivalence` identifies finite-projective modules with
ordinary connections and horizontal maps over the base algebra with
compatible chartwise objects and arrows on a finite spanning principal
cover. The pairwise transitions on tensor overlaps assemble into
effective module data, and the connection and horizontal arrows glue on
the resulting finite-projective module. The inverse is restriction, with
unit and counit checked. The rational test changes frames on D(X) and
D(1−X) and checks a nonidentity sign map through the actual unit. This
does not yet restrict the equivalence to integrable connections or treat
derived families.

### Integrable affine connection descent

`GLCCurveFlat.integrable` identifies global flat finite-projective
connections and horizontal maps with compatible flat objects and arrows
on a finite spanning principal cover. Intrinsic curvature is linear,
is natural for horizontal maps, and commutes with restriction. Its
vanishing is detected on the cover, so the ordinary descent equivalence
restricts to the full subcategories of flat objects. On the rational
polynomial plane the test distinguishes d+dX from d+X dY on the cover
D(X), D(1−X). This is ordinary affine descent, not a construction of
derived local systems or a result about general curve families.

### Strict homotopy tracks for canonical Amitsur diagrams

For a faithfully flat cover, actual chain homotopies between fixed
base maps are equivalent to strictly compatible families of homotopies
on the canonical Amitsur diagram. The comparison respects every
simplex operator and vertical composition, and preserves and reflects
degree −2 boundaries. The split rational cover distinguishes +1, −1
and zero tracks with identical endpoints. Naturality is strict here;
no identification with a localized mapping space or homotopy-coherent
descent is asserted.

### Binary coherence for chosen Amitsur squares

`GLCAmitsurNaturalityCell` records chosen chain homotopies for the
naturality squares and the degree −2 filler for a composable pair.
The rational additive-length choice admits binary fillers. Opposite
nonzero tracks assigned to the two paths around a simplicial relation
give an obstruction: no family extending those choices has every
binary filler. This compares explicit low-degree data, not localized
mapping spaces or homotopy-coherent descent.

The ternary Amitsur check compares the two binary reductions of a composable
triple. Their signed degree −2 difference is closed, and a ternary filler
is a chosen degree −3 primitive of that difference. A common change on
shared arrows leaves the defect unchanged; perturbing the binary fillers by
boundaries transports the ternary witness by an explicit correction. The
rational tests give both a filling with nonzero faces and an obstruction
after changing signs on the binary witnesses starting at the vertex; the
disk test reads both entries of the odd differential. This only controls
chosen data through triples, not arbitrary higher coherences or localization.

The first three normalized bar columns (objects, arrows and composable
pairs) now form a signed mapping complex in all total degrees, with the
pair coordinate given the opposite sign from the usual totalization.
Degree-zero cycles are equivalent to object maps, naturality paths and
binary witnesses. In its degree-zero homology, equal classes differ by a
degree-minus-one boundary; such a change preserves whether the chosen data
admit a ternary filler at a given triple. The rational test separates two
classes with identical lower data and different nonzero pair data.
This is homology of a truncated bar complex, not a descent theorem or a
calculation of localized mapping spaces.

For diagrams supplied with Amitsur coefficient actions, the three-column
bar complex has a scalar-compatible subcomplex. The differential preserves
compatibility along all simplex operators, and inclusion takes each
compatible degree-zero class to its underlying bar class. Over the split
faithfully flat cover ℚ → ℚ × ℚ, the two rational classes remain distinct.
A pair coordinate that sends a nonzero class to the wrong tensor slot
fails scalar compatibility. These checks neither identify the subcomplex
with localized mapping spaces nor prove homotopy-coherent descent.

For a faithfully flat algebra with a chosen algebra retraction, canonical
base chain maps modulo chain homotopy inject into degree-zero homology of
the scalar-compatible three-column bar complex. Reading the vertex with
the retraction is a left inverse to this section. Over ℚ → ℚ × ℚ the
identity on the test complex is detected, but two distinct signed bar
classes have the same vertex reading, and their nonzero difference is
outside the image of the section. This is a comparison for canonical
diagrams in the truncated bar model, not a localized mapping-space result.

The ternary obstruction factors through degree-zero homology of the
scalar-compatible three-column bar complex. It is computed on each
composable triple modulo the row boundaries of semilinear degree −3
entries along the composite. Simultaneous vanishing is equivalent to
existence of normalized ternary fillers for a representative of the
class. In the split rational test, the unit-face family survives while a
signed difference gives a nonzero obstruction. This only addresses the
first extension past the three-column model, not all higher coherences or
localization.

For canonical Amitsur diagrams of a split algebra, the prism construction
contracts closed horizontal rows in degrees one and two. Extending the
row formulas from tensor generators gives a normalized semilinear
degree-minus-one cochain; the signed horizontal parts recover the chosen
arrow and pair coordinates on generators when the corresponding rows
are closed. This does not yet identify the image of base classes:
the compatibility with the vertical differential is separate.

For canonical diagrams of a faithfully flat algebra with an algebra
retraction, when both base complexes have zero differential, the prism
correction identifies the image of base maps in the scalar-compatible
three-column bar homology: a class lies in that image exactly when it has
a normalized ternary extension, or equivalently is fixed by the vertex
section projector. The rational control identifies the surviving class
with the base identity and retains the opposite sign obstruction. No
claim is made here for nonzero base differentials or full coherent descent.

With arbitrary base differentials, the split prism identities retain the
next horizontal boundary instead of setting it to zero. The object
correction's vertical differential measures the difference from the
vertex-evaluated base map on generators. The binary and ternary
differential equations likewise identify the next signed rows and give
the vertical differential of the arrow correction. The pair correction
and the resulting image criterion for nonzero differentials are separate.

In canonical diagrams of a faithfully flat algebra with an algebra
retraction, the pair correction completes the signed prism for arbitrary
base differentials. A class in degree-zero homology of the scalar-compatible
three-column bar complex comes from a base chain map modulo homotopy
exactly when it admits a normalized ternary extension. This is equivalent
to being fixed by the vertex section projector. A split rational disk
test exercises two nonzero coordinates of the odd vertical differential.
The result does not identify localized mapping spaces, remove the
splitting hypothesis, or prove unrestricted higher descent.

Tensor products of flat finite-projective affine connections are flat:
the curvature of the tensor connection is the sum of the two induced
curvatures. Over each principal chart the tensor/base-change isomorphism
and its inverse are horizontal. Over ℚ[X,Y] the tensor of the lines with
forms dX and dY has both coefficients equal to one on the generator,
and the chartwise comparison applies on D(X) and D(1−X). This is a
chartwise tensor comparison, not monoidal descent or derived LocSys.

Tensor products of horizontal maps are horizontal, as is the base
associator. The chartwise tensor comparison is natural for these maps
and compatible with reassociation. The rational regression tensors
multiplication by minus one with multiplication by two, and checks both
a nonzero base value and the signed chart square. These are chartwise
coherence squares, not a bundled monoidal descent equivalence.

The trivial line with its ordinary differential is a flat tensor unit.
The two unit maps and the symmetry are horizontal, and the chart tensor
comparison respects both unit squares and the symmetry square. The
rational tests read a nonzero −X under contraction and distinguish the
positions of the scalar and signed factor under exchange on each chart.
This does not yet bundle monoidal descent or identify overlap transition
maps for the explicit pointwise chart tensor.

[Bundled monoidal restriction](GLCCurveTensorMonoidal.lean) equips
finite-projective flat affine connections and horizontal maps with a
monoidal category structure via the faithful underlying module functor.
For a finite spanning principal cover, restriction to each chosen chart
is strong monoidal, with the previous horizontal comparison maps.
The [signed tests](GLCCurveTensorMonoidalTest.lean) check tensor and unit
coefficients and the inverse tensor comparison. No bundled braiding, tensor
on arbitrary overlap families, or monoidal descent equivalence is claimed.

[Ordered tensor transition](GLCCurveTensorOverlap.lean) constructs the
tensor product of two transition maps on the actual double localization.
It is natural for descent morphisms. The [horizontal and diagonal laws](GLCCurveTensorHorizontal.lean) use both Leibniz summands; the
[conjugation comparison](GLCCurveTensorCarry.lean) proves horizontality
after identifying the two tensor presentations. Signed tests on D(X)
and D(1−X) keep the ordered coefficients 2 and −3 visible.
This does not prove a triple-cocycle equation or compare with restricting
the global tensor; no monoidal descent structure is claimed.

[Pointwise module tensor descent data](GLCCurveTensorDescentDatum.lean)
identifies the actual ordered double-overlap transition with restriction
of the tensor of invariant sections. The two scalar laws, diagonal and
triple cocycle hold for the explicit transition. Tests read the three
coefficients 2, −3 and 5 on both triple routes. This is underlying ordinary
module descent, not the horizontal connection comparison or a monoidal
descent equivalence.

[Pointwise tensor of flat connections](GLCCurveTensorPointwise.lean) equips
the explicit module tensor on the charts with its connection and horizontal
arrows. Base change of the comparison is horizontal on actual double
overlaps. The tensor of the realized global flat connections restricts to an
isomorphic flat chart family, with the original transition maps, not just
objectwise isomorphisms of charts. Signed tests use an exact and a trivial
rational line and read the inverse on a tensor generator. This packages
the comparison on objects and the explicit tensor of arrows; naturality
of the comparison as a bifunctor and bundled monoidal coherence remain
separate.

[Symmetric monoidal flat affine descent](GLCCurveSymmetricDescent.lean)
uses the natural comparison between restricting the global tensor and
forming the pointwise tensor on the cover. The chart tensor objects,
horizontal maps, and swap are the explicit overlap constructions.
A fully faithful descent functor induces the associator, unitors,
pentagon and hexagons from the global symmetric monoidal category.
The equivalence and inverse are braided monoidal. The signed chart
regression checks the actual flip on the exact and trivial lines.
This concerns **ordinary** finite-projective flat connections over an
affine base with a finite spanning principal cover. No statement of
derived affine descent, stack descent, or derived local systems is implied.

[First infinitesimal neighborhood of the diagonal](GLCFirstJetsSplit.lean)
identifies the actual quotient (A ⊗ₖ A)/I² with the split square-zero
extension A ⋉ Ω[A/k]. The two algebra maps give (a,0) and (a,Da).
The second action has the off-diagonal differential term, witnessed
by the coefficient 1 of dX over a rational polynomial ring.

[Actual affine first jets](GLCFirstJetsComparison.lean) identify the
tensor of the diagonal quotient along its first algebra map with the
jet module for its second action. The projection is the tensor of
the diagonal augmentation. [Splittings](GLCFirstJetsSplittings.lean)
recovers ordinary Leibniz connections from actual linear splittings.
This is first-order affine algebra, not a stratification or crystal.

[Actual first-jet naturality](GLCFirstJetsNaturality.lean) compares
the tensor map id ⊗ f with the jet-model map and characterizes horizontal
maps by commuting with the actual splittings. For the trivial connection
on a rational polynomial ring, multiplication by X fails this square:
the differential of X contributes coefficient 1.

[Order-two affine diagonals](GLCSecondJetsDiagonal.lean) use the
cube of the two-point multiplication kernel and the cube of the total
three-point multiplication kernel. The three directed face maps descend
to these quotients, and the signed long-edge difference is the sum of
the two short-edge differences. In the rational polynomial test, the
actual three-point quotient evaluates the mixed product to st ≠ 0
and the long-edge square to 2st ≠ 0. This identifies a genuine
second-order term, not a curvature equivalence or stratification.

[Finite affine jet localization](GLCJetLocalEquiv.lean) identifies
the actual diagonal quotient after inverting the left image of s with
the actual diagonal quotient of A[s⁻¹] at every finite order. The right
image of s is automatically a unit. Both localized endpoints and the
[augmentation](GLCJetLocalAugment.lean) are preserved. The order-two
[Laurent chart test](GLCJetLocalReciprocalTest.lean) reads the right
reciprocal coordinate and verifies the nonzero quadratic term in the
transport, which is missed by keeping only the linear term. This is
not an infinite-order, stack-level, or derived comparison.

[Three-point finite jet localization](GLCTripleJetsLocalEquiv.lean)
uses the total diagonal kernel, generated by differences from the
first endpoint. Inverting the first value of s identifies the actual
three-point quotient with that on A[s⁻¹], preserving all three
endpoint maps. The comparison is [natural in the directed face maps](GLCTripleJetsLocalFaces.lean) from the two-point quotient. The mixed
order-two rational class is still nonzero on the open D(1+X).
This is not a curvature equivalence or a derived crystal.

[Ordinary exponential transport on the second diagonal](GLCJetExponential.lean)
uses the positive signed difference and the finite nilpotent exponential.
It is a unit, respects addition of inputs, and obeys the triangular
cocycle on the actual three-point quotient. The [rational control](GLCJetExponentialRational.lean)
checks the opposite linear signs for transport and its inverse, with
the same nonzero mixed term. Separately, the [affine polynomial operator](GLCJetExponentialPolynomial.lean)
f ↦ f′ + f is bijective, whereas the ordinary derivative kills constants.
These are ordinary controls, not a derived exponential crystal, an
all-orders construction, or an identification of a vacuum pushforward.

[A two-term DG exponential-frame control](GLCDGExponentialFrame.lean)
uses the cochain complex for du=x² over ℚ[x]. The residue class of x
is nonzero square-zero while x itself is not nilpotent. The
[substitution cochain map](GLCDGExponentialEdge.lean) sends x to x+x²,
and its transported degree-zero frame differs by x², a boundary but
not zero. Multiplication by 1+x is a [cochain homotopy equivalence](GLCDGExponentialHomotopy.lean), while not a polynomial unit.
This is a local comparison model; it is not a construction of the
upstream DG prestack section or identification of a vacuum pushforward.

[Pure-gauge transport](GLCJetGaugeTransport.lean) is G(source)⁻¹G(target)
on the actual finite diagonal. It obeys the ordered cocycle on the
actual total-order three-point quotient and commutes with principal
localization. The [rank-two rational test](GLCJetGaugeOrderedTest.lean)
uses two shears in the actual sampled triple. The long-edge upper-left
entry reads 1+st, while reversing the short steps reads 1, with st
nonzero. This checks the order of composition; it does not assert that
every flat connection is a pure gauge.

[Polynomial coordinates for the actual affine diagonal](GLCPolynomialJetCoordinates.lean)
identify the two-endpoint tensor product with polynomials in signed
differences over the left endpoint. The right endpoint sends each
variable to its left value plus its difference, and the multiplication
kernel corresponds to the ideal of difference variables. The actual
finite quotients are compatible with restriction in order
([comparison](GLCPolynomialJetTruncation.lean)). The
[rational mixed sample](GLCPolynomialJetMixedTest.lean) reads the nonzero
quadratic long-edge class in the explicit order-two quotient.
This is the polynomial affine model, not descent on arbitrary smooth schemes.

[Framed polynomial-plane curvature](GLCFramedIntrinsicCurvatureMatrix.lean)
identifies actual Kähler curvature for d+U dX+V dY over ℚ[X,Y] on a
finite free module with ∂X(V)−∂Y(U)+UV−VU in the dX∧dY frame. The
connection is flat exactly when this matrix is zero. The
[rank-two tests](GLCFramedCurvatureTest.lean) isolate the derivative
term, both signed diagonal entries of the commutator, and a nonconstant
flat pair. This is an intrinsic ordinary calculation; it does not
identify arbitrary jet stratifications or prove descent.

[Three-point polynomial coordinates](GLCTriplePolynomialCoordinates.lean)
write the actual iterated tensor product in two sets of signed successive
differences over the first endpoint. The
[finite-order comparison](GLCTriplePolynomialJetCoordinates.lean) identifies
the total diagonal powers with powers of the difference-variable ideal.
The directed faces send differences to the first or second family, or
their sum for the long edge. The [middle coefficient map](GLCTriplePolynomialFaceMaps.lean)
uses the middle endpoint, not the original one; the
[rational mixed term](GLCTriplePolynomialJetFaces.lean) is nonzero.
This is an explicit polynomial jet model; it is not a curvature calculation
or an equivalence of categories of stratifications.

[Evaluation on the actual polynomial triple jets](GLCTriplePolynomialEvaluation.lean)
accepts arbitrary difference-coordinate values in a nilpotent ideal,
provided its indicated power vanishes. The
[two routes in the square-zero rectangle](GLCTripleRectangleSamples.lean)
use that constructor on the actual quotient. The routes start at the
same source, see the signed short increments in opposite orders, and
agree on every coordinate of the long endpoint. This does not yet
compare their ordered matrix products or identify curvature.

[Curvature in the sampled actual rectangle](GLCTripleIntrinsicRectangle.lean)
compares the two directed path matrices on the actual order-two triple
quotient after evaluating the two square-zero routes. Their mixed
coefficient is the signed derivative/commutator matrix, and equality
of these two sampled matrices is equivalent to intrinsic ordinary
flatness on the rational polynomial plane. If the paths came from a
common actual long edge, the comparison forces the curvature matrix
to vanish. The positive flat, derivative-only failure, and ordered
commutator failure are checked separately. This is not construction
of a stratification from flatness or a global result.

[First Taylor coordinates](GLCJetFirstTaylorEndpoint.lean) read the
actual first-jet endpoint through the polynomial partial derivatives.
On three-point coordinates the [middle-endpoint Taylor remainder](GLCJetMiddleTaylor.lean)
lies in the square of the difference ideal. In the
[actual order-two quotient](GLCJetActualQuadraticProduct.lean) this
ideal is cube-zero: the ordered product of the linear terms must be
retained, as the [noncommuting test](GLCJetActualQuadraticTest.lean)
shows. The [polarization identity](GLCJetQuadraticPolarization.lean)
uses equality of the two signed derivative/commutator coefficients,
and the [finite matrix inverse](GLCJetQuadraticUnits.lean) has the
negative linear and positive quadratic signs. These are ingredients
for order-two transport, not yet a full construction from flatness.

[Covariant commutation](GLCJetCovariantCommutation.lean) identifies the
ordered direction commutator with the intrinsic curvature matrix.
The [square-zero extension](GLCJetSquareZeroCovariant.lean) packages
each covariant direction as an honest algebra derivation, and
flatness makes those [lifted derivations and their iterates commute](GLCJetCommutingExtension.lean).
The [binomial Leibniz formula](GLCJetIteratedLeibniz.lean) then
[projects to the module coefficient formula](GLCJetCovariantLeibniz.lean).
A [rank-two signed test](GLCJetCovariantIterationTest.lean) reads
`-2` from a nonzero middle binomial term; both endpoint terms vanish.
This does not yet construct divided-power jet transport or prove its
cocycle condition.

[Rational factorial weights](GLCJetFactorialWeights.lean) absorb the
binomial factors in the [divided Leibniz rule](GLCJetDividedLeibniz.lean).
The [two-direction construction](GLCJetBivariateDivided.lean) has a
product convolution, and commuting derivations give the corresponding
two-direction composition rule with both binomial factors retained.
The [covariant version](GLCJetCovariantDivided.lean) projects the algebra
rule back to module coefficients; the [rank-two control](GLCJetCovariantDividedTest.lean)
reads `-1` after dividing the raw second iterate by `2!`.
These are coefficient identities, not yet a transport cocycle on
actual polynomial jets.

[Finite-order polynomial transport](GLCJetTransportConstruction.lean)
places the divided covariant series in the actual two-endpoint jet
quotient on the rational polynomial plane. Its homogeneous layers lie
in the indicated powers of the difference ideal, so the series
[restricts through the whole jet tower](GLCJetTransportRestriction.lean).
The [first-order map](GLCJetTransportFirstOrder.lean) uses the target
endpoint scalar action; the [signed rank-two test](GLCJetTransportActualTest.lean)
checks it after restricting from order two. The finite-order endpoint
law below extends that first-order calculation.

[Ordered covariant coefficient convolution](GLCJetTransportCoefficientProduct.lean)
uses no flatness assumption. [Finite nilpotent convolution](GLCJetFiniteConvolution.lean)
gives a [ring map for ordered Taylor evaluation](GLCJetFiniteTaylorHom.lean)
without requiring the two derivations to commute. Checking the two
[polynomial generators](GLCJetTaylorGenerator.lean) identifies this
[scalar map with the actual target endpoint](GLCJetTaylorActualEndpoint.lean)
at every positive order. The [order-two product test](GLCJetTaylorEndpointTest.lean)
retains the mixed increment.

[The module endpoint law](GLCJetTransportEndpointLaw.lean) compares the
rectangular coefficient sum with the degree-triangular sum in the
actual diagonal quotient: all discarded monomials have total degree
at least the truncation exponent. The coefficient convolution therefore
gives target semilinearity at every finite order, without flatness.
At order zero the two scalar endpoints agree. The
[signed rank-two tests](GLCJetTransportEndpointLawTest.lean) read the
negative mixed term at order two and the specialization at order zero.
The inverse is supplied by the framed matrix construction below.


[Finite-order framed transport is invertible](GLCJetTransportMatrix.lean).
The columns of its matrix are the transported standard basis vectors.
After subtracting the identity, the entries lie in the polynomial
difference ideal; the [matrix ideal-power bound](GLCJetMatrixNilpotent.lean)
makes this correction nilpotent in every finite jet quotient. The
resulting linear equivalence reads the actual Taylor series on vectors
with coefficients at the target endpoint, and the forward matrices
restrict through the jet tower. This does not require flatness: the
[curved rank-two control](GLCJetTransportMatrixTest.lean) has a nonzero
curvature entry and an explicit off-diagonal first-order transport
entry. The flat three-point cocycle is proved separately below.


[Flat transport satisfies the finite three-point cocycle](GLCJetTransportFlatCocycle.lean)
in the actual total-order quotient of the framed rational polynomial plane.
The [signed face maps](GLCJetTransportTripleEdges.lean) make the long step
the sum of the two short steps. For the second short step, the
[coefficients are evaluated at the actual middle endpoint](GLCJetTransportMiddleTaylorAll.lean).
The [short-edge matrix product](GLCJetTransportCocycleConvolution.lean)
therefore reads composition of the covariant coefficients. Flatness gives
[the binomial composition rule](GLCJetTransportComposeCoefficients.lean), which
matches the [finite long-step expansion](GLCJetTaylorStepAddition.lean).
The common difference ideal kills out-of-range terms. The
[rank-two flat example](GLCJetTransportFlatCocycleTest.lean) uses two
nonconstant coefficients. The [wrong-middle-endpoint control](GLCJetTransportMiddleControl.lean)
detects the lost mixed monomial at order two. These are ordinary framed
polynomial statements, not descent on arbitrary charts or derived crystals.


[Finite quotients of a formally étale augmentation](GLCFormallyEtaleQuotientPowers.lean).
For a formally étale algebra R → S and an ideal J of S such that the
map R → S/J is surjective, the canonical map identifies the quotients
by every positive power of J and of its inverse image in R. The inverse
comes from [unique nilpotent lifting](GLCEtaleFiniteAugmentation.lean) and
respects the same [transition maps](GLCFormallyEtalePowerTower.lean) as
the forward map. The [split-sheet test](GLCFormallyEtaleSplitSheetTest.lean)
keeps a nonzero dual-number direction on the selected component and
kills the other component's idempotent. A [ramified square](GLCEtaleRamificationControl.lean)
supplies a negative lifting test. This is an abstract algebra lemma,
not yet the identification of a chart's actual tensor diagonal.

[Mixed tensor diagonals on formally étale charts](GLCEtaleLeftJets.lean).
Lean identifies actual finite two- and three-point diagonal quotients
when the first chart is fixed and the other tensor factors are replaced
along a formally étale map. The [pair](GLCEtalePairMixedIdeal.lean) and
[triple](GLCEtaleTripleMixedIdeal.lean) ideals are extended from the smaller
chart. The [face comparisons](GLCEtaleLeftJetFaces.lean) use the actual
lifted middle endpoint for the face from point 1 to point 2. A
[nonzero order-two test](GLCEtaleMiddleFaceTest.lean) distinguishes that
endpoint from the initial one. These are ordinary finite-jet comparisons,
not derived descent.

[Base change for finite jets on formally étale charts](GLCEtaleJetBaseChangeEquiv.lean).
The left-endpoint scalar extension of the actual two- and three-point jet
rings agrees with the corresponding jet rings of the formally étale
chart. Pure tensors give explicit reads in every endpoint. The
[quadratic test](GLCEtaleJetBaseChangeTest.lean) keeps the nonzero mixed
term on the identity chart. This is not yet chart-independent connection
transport or derived descent.

[Coefficient detection in finite polynomial jet rings](GLCJetLowCoefficient.lean).
The power of the variable ideal equals the polynomials whose coefficients
below the corresponding total degree vanish. These coefficients define
linear maps on the quotient and jointly detect equality. The
[signed regression](GLCJetLowCoefficientTest.lean) sends the negative
product of two successive differences on the actual triple tensor
diagonal through its coordinate isomorphism and reads coefficient −1.
The coefficient recurrence for arbitrary stratifications is separate.

[Extending derivations across formally étale charts](GLCEtaleDerivationExtension.lean).
A base derivation with values in the chart ring has a unique extension, via
the base-change equivalence for Kähler differentials. The extension
[preserves commutation](GLCEtaleDerivationsCommute.lean), in particular for
[the two coordinate partials](GLCEtalePartialDerivations.lean).
A [scalar square-root control](GLCEtaleSquareCoverSign.lean) tests ordered
second-order exponential transport: the correct midpoint cancels the mixed
term; freezing the wrong midpoint leaves coefficient 1/4. This control uses
ordinary dual numbers, not arbitrary chart transport or derived descent.

[First-jet uniqueness for finite scalar cocycles](GLCJetFiniteScalarCocycleUnique.lean).
On polynomial charts over a rational algebra, normalized scalar cocycles
with the same first jet agree at every finite order where both are defined.
The leading difference at each higher degree is additive and hence vanishes.
The [actual middle face](GLCJetLeadingMiddleFace.lean) may freeze coefficients
only in top degree modulo the next power. Over the rationals, the
[quadratic test](GLCJetFiniteScalarCocycleTest.lean) distinguishes a valid
truncation of the exponential from its linear part, whose order-two defect
has mixed coefficient −1. This is an ordinary polynomial-chart result,
not a matrix, general chart, or derived comparison.

[First-jet uniqueness for finite matrix cocycles](GLCJetActualMatrixCocycle.lean).
On polynomial charts over a rational algebra, two finite-rank normalized
matrix cocycles on the actual tensor-quotient jets agree if they agree
under first-order truncation. The proof keeps the order of matrix
multiplication and uses the true three face maps. In the
[rank-two checks](GLCJetActualMatrixCocycleTest.lean), a shear satisfies
the cocycle, while noncommuting short faces give a signed mixed-term
obstruction. This is uniqueness for existing ordinary cocycles, not
existence on general charts or a derived comparison.

[Nonlinear coordinate test for exponential transport](GLCJetNonlinearFrameFixture.lean).
The [actual triple endpoint map](GLCJetNonlinearEndpointFixture.lean)
samples the order-two tensor quotient at a rational square-zero rectangle.
Under u = x + x² the three endpoint values are 2, 2+s, 2+s+t.
The ordinary exponential frame has mixed coefficient 1; freezing the
wrong midpoint gives 7/9 and linearizing the change gives 11/9.
Reversing transport gives the inverse. This is a concrete local
comparison test, not a chart-independence theorem or upstream replay.

[Homogeneous endpoint comparison on actual triple jets](GLCJetHomogeneousActualEndpoint.lean).
For any commutative base algebra, a homogeneous expression of degree n in
the successive differences has the same image at order n whether its
coefficients are read at the middle or initial endpoint. The proof uses
[ideal-valued evaluation congruence](GLCJetHomogeneousIdealTop.lean):
changing coefficients modulo an ideal changes the degree-n evaluation
only in its (n+1)-st power. This does not equate the full endpoint maps
or yet prove uniqueness on formally étale charts.

[Polynomial coordinates on formally étale two-point jets](GLCMixedPairPolynomialCoordinates.lean).
On the mixed tensor of the chart ring with the polynomial base, signed
differences give polynomial coordinates over the chart ring. Zero
difference is diagonal restriction, so the isomorphism respects ideal powers.
The formally étale comparison gives the actual two-point jet rings in these
coordinates, naturally under finite truncation. The reversed difference
reads −1 in the corresponding first-order coordinate. The triple ring and
comparison of all three face maps are separate.

### Three-point polynomial coordinates on a formally étale chart

`GLCMixedTriplePolynomialCoordinates.lean` identifies the mixed three-point
ring with a polynomial ring over the initial endpoint, using successive
differences. The mixed fold is zero-difference evaluation, so the
identification descends through every power of the augmentation ideal.
The canonical formally étale comparison then gives coordinates on the
actual finite three-point jet ring. The directed 01 and 12 differences
land in separate variable families, and subtracting the latter from the
former reads as +1 and −1 in the two corresponding first-order directions.
This result does not yet identify the full face maps (notably the middle
scalar action on face 12) or prove étale cocycle uniqueness.

### Actual face formulas in formally étale jet coordinates

`GLCEtalePolynomialFaces.lean` conjugates the genuine pair-to-triple face
maps by the previously checked formally étale coordinate comparisons.
The pair difference maps to the first step on 01, the sum on 02, and
the second step on 12. Constant coefficients point to the initial
endpoint on 01 and 02, and to the actual middle endpoint on 12.
The latter agrees with the initial coefficient after augmentation,
but not on all higher jets: on a rational polynomial chart the
middle generator reads +1 in the first-step direction, versus zero
if the coefficient is frozen. This does not yet prove formally étale
cocycle uniqueness or derived interoperability.

### First-jet uniqueness for formally étale matrix cocycles

The `GLCEtaleLeadingFaces` and `GLCEtaleMatrixUniqueness` modules show
that two already existing normalized matrix cocycles on the actual
finite tensor-jet quotients of a formally étale polynomial chart over a
rational coefficient algebra agree if their first jets agree. The actual
middle endpoint is frozen only in the top homogeneous component: the
change in coefficients contributes one extra power of the diagonal ideal.
The ordered matrix product cancels to an additive leading defect, which
vanishes in degree at least two. Truncation compatibility then gives the
finite-order induction. A rational quadratic detects the mixed term, and
a nonzero shear has the resulting first-jet characterization. This is
an ordinary, framed and conditional uniqueness theorem, not an existence
theorem, an upstream replay or a derived comparison.

### Nonlinear square-chart principal-parts benchmark

The square chart ℚ[x] → ℚ[u,u⁻¹], x ↦ u², is formally étale. In its
actual second-order pair-jet ring, the right image of u has the
coefficient reads 2, +1/4, −1/64 after specializing the left u to 2.
The signs of the increment and its reverse are checked. A linearized
endpoint passes the first-order comparison but its square has a
spurious +1/16 in degree two. On the actual three-point ring, the two
short-edge coordinates give t/4 − st/32 at the moving midpoint versus
t/4 at a frozen midpoint. This is a benchmark on this repository's
Lean pin for a potential comparison with the upstream scalar operator,
not an upstream build or a comparison of derived crystal categories.

### Normalized Amitsur word contraction over a unital linear functional

The affine mapping model uses a unit-preserving linear functional, not
an algebra retraction. The Gaussian cover is faithfully flat and has no
algebra retraction. A signed ternary correction identifies extendibility
with the strict image, with arbitrary internal differentials. In the
normalized semilinear word model the contraction formula
`DK + KD = id − residual` holds in all lengths and agrees
with the previously checked three-column differential under its pair
sign convention. Tests include a necessary nonzero vertical correction
and a fourth-column Gaussian discrepancy for a wrong sign or omitted
term. This is a contraction of the specified word model. It gives a natural chain homotopy equivalence
between the strict Hom complex and the normalized semilinear product
total. A bounded-source cutoff and an infinite-support test distinguish
the product total from a finite-column calculation. None of this is an
identification with localized mapping spaces or a proof of general
homotopy-coherent descent.

### Exact cocone transport across full final order maps

For the coherent diagram model used here, a full final order map from
a filtered source supplies a section-lifting property. This lifts a
prescribed universal cocone without changing its apex, with exact
restriction along the common row; the comparison applies to every
perfect probe. The rational example has signed triangles with identical
edges on a shared final row that is filtered, admits no countable
cofinal sequence, and has no simplicial retraction. A supplied walking isomorphism can replace literal agreement on the
common final row. One coherent cylinder fixes both restrictions and the
apex. A smaller strict
cofinal subdiagram still exists; this is not a proof of unrestricted
compactness or general homotopy-coherent finality.

### Finite-order transport existence on formally étale charts

For a supplied formally étale one-variable polynomial chart over a
commutative rational algebra, the coordinate derivation extends and its
finite Taylor sum agrees with the actual second endpoint. The ordered
matrix coefficient recurrence constructs normalized, invertible
finite-order transport with prescribed first jet and the actual
three-point cocycle, compatibly with truncation. Prior first-jet
uniqueness applies in every positive order. The square-chart tests
distinguish the two ordered mixed terms from the swapped product;
the base-parameter test keeps the underlying coefficient fixed.

On a supplied two-coordinate chart, the commuting-covariant-operator
criterion gives the expected curvature matrix and the two orders of
directional transport agree on a finite rectangle when each second
leg is evaluated at its translated point. A noncommuting variable
matrix control detects freezing that point. Under the two-coordinate
flatness equation, the ordered product satisfies the actual three-point
cocycle in every total-degree finite quotient, with compatible
truncations and diagonal normalization. The signed control reads
zero on the actual midpoint and −st on the frozen alternative.
For a finite free Leibniz connection the actual étale Kähler coframe
identifies intrinsic curvature with the signed coordinate expression.
Thus intrinsic flatness yields the all-orders cocycle in this setting.
Regression values −1, 0, +1 distinguish nonflat from flat inputs.
For two supplied charts on the same framed module, first-jet uniqueness
identifies their transports in every finite actual quotient. A nonlinear
coordinate test detects the nonzero mixed change before comparison.
This is the classical framed construction on supplied charts, not
global gluing, a derived comparison, or verified upstream interoperability.

### Ordinary derived morphisms and based simplicial loops

For the specified two-term monic projective resolution and target
degree hypothesis, the resolved normalized word model computes
ordinary derived Hom, and its based simplicial path-groupoid
automorphisms compute shifted ordinary derived Hom. The comparison
is natural under the specified change of projective resolution.
In the nonsplit integral Gaussian test, the localized roof is nonzero
of order two although unresolved strict maps vanish. The actual
based edge has a filling after double traversal but not a contraction
of the single traversal, and a comparison acting by three with no
strict inverse fixes its class. This is not an equivalence of fully
localized homotopy-coherent mapping spaces or a geometric-realization
comparison.

### Final-section composition and sequential product rows

For nested full final order maps, direct and two-stage extension
are compared by a simplicial homotopy fixing the inner restriction
and apex. A terminal row in a product index gives the required
final-section comparison even for a non-posetal factor. In the
rational example, one coherent diagram detects
distinct parallel arrows while retaining non-strict triangles; it
cannot factor through the first projection. For a sequential row
with the verified final-section property, every universal cocone
is preserved by each perfect probe. This includes the specified
product with a terminal-object factor. It does not remove the
sequential/final-section hypothesis for unrestricted compactness.

### Gluing ordinary finite-order jet transport and its cocycle

On a supplied finite spanning principal-open cover with free frames
and flat connection, the ordinary local jet matrices are compatible
on the actual overlaps and glue to an isomorphism between the two
endpoint pullbacks. The comparisons include change of frame and
horizontal maps tested via a graph shear. For the specified charts
the descended isomorphism respects truncation, restricts to the
identity on the diagonal, and satisfies the directed three-point
cocycle in every finite-order quotient. A rational control detects
the negative mixed term in a descended composite after nonlinear
coordinate and frame change. No general result for arbitrary schemes,
derived crystals, or external formalization is asserted.

### Bounded projective models and a based dg deformation retract

Bounded-above termwise projective complexes compute shifted ordinary
derived Hom. For chosen finite-interval projective resolutions, the
stated target degree hypotheses, and a chosen unit-preserving linear
functional on the cover, the canonical normalized word model computes
the corresponding shifted morphisms in each nonnegative homology
degree. For connective targets the appropriate resolution change is a
quasi-isomorphism, and the checked Dold–Kan comparison is a based
simplicial homotopy equivalence. The specified word object also has a
strong deformation retract onto inverse Dold–Kan of the good
truncation of actual dg Hom. The comparison fixes the embedded dg
object. The integral Koszul control retains a nonzero order-two class
under a nonisomorphic comparison and checks its doubled boundary.
There is no categorical localization or general derived descent
claim in this tranche.

### Ordinary equivalence of flat connections and jet towers

For a supplied finite spanning principal-open atlas with rational
formally étale two-coordinate charts and local free frames, an
unframed normalized order-two transport satisfying the actual
three-point cocycle induces a flat connection by its first jet.
The comparison proves compatibility of recovery with localization
rather than assuming it. Any compatible tower of transports is
recovered at every finite order by localization and first-jet
uniqueness. Horizontal maps are exactly tower-intertwining maps and
intertwining is detected at order one. These constructions give an
ordinary categorical equivalence with unit, counit and triangle
identities, allowing different local finite ranks. The signed
rational tests distinguish a curved normalized jet from an actual
cocycle, and a nonconstant nonhorizontal map from moving-frame
intertwiners. This is not unrestricted descent, derived comparison,
or an identification with an external formalization.

### Relative and higher based classes over strict filtered systems

For strict filtered systems of field complexes, the actual right
mapping simplices of bounded finite-dimensional probes admit finite
stage lifts with prescribed faces. Equality and prescribed
nullhomotopies can be witnessed after a later transition; transition
maps need not be monic or split. A later-stage signed coherent
triangle keeps its nonzero homotopy, and the higher based relative
classes are identified with normalized homology with compatible
group structure and finite-dimensional replacement. Rational tests
distinguish a nonzero degree-two class killed by a transition from
two continuing classes of opposite signs. These are coherent
parameters over strict filtered systems, not a general theorem
for homotopy-coherent indexing or geometric realization.

### Intrinsic Amitsur composition and the enriched word category

The normalized semilinear word complex has intrinsic composition by
ordered cuts, not by a choice of linear functional. Lean checks
scalar transport, normalization, Leibniz, units and associativity.
Through good truncation and Dold–Kan this gives strictly unital and
associative operations on the actual simplicial modules. The base
dg embedding is strictly multiplicative for the specified
nonnegative complexes. A unit-preserving linear functional gives a
pointed mapping comparison; its existence follows for the proved
finite locally free faithfully flat (and projective) cases. The
functional need not be a ring map. The Gaussian tests distinguish
intrinsic from projected composition and verify higher unit
coherence of the projected product. Neither an enriched inverse nor
a localization universal property is asserted here.

### Symmetric monoidal ordinary transport and polynomial-line controls

On the same supplied rational formally étale two-coordinate atlas, the
ordinary connection/jet-tower equivalence respects tensor products
and the scalar unit. The finite-order tensorators use actual endpoint
maps and both Leibniz summands. The functors are strong braided
monoidal and their unit and counit are monoidal natural isomorphisms.
A signed rational triple tensor distinguishes the two rotations.
Separate polynomial-line controls check ordinary functions and the
nontrivial scalar connection d+X dX, with two independently read
coefficients in the order-two quotient. The
[upstream crosswalk](UPSTREAM-RANK-ONE-COMPARISON.md) distinguishes
verified local formulas from the native action and comparison still
needed on Jordan–Anthropic's own pin.

### Intrinsic word comparison without a linear splitting

For an arbitrary faithfully flat cover, the intrinsic word Hom
comparison is a quasi-isomorphism for bounded, degreewise
projective nonnegative sources and nonnegative targets. It gives
a based simplicial homotopy equivalence after good truncation and
Dold–Kan without a chosen linear retraction. In the specified
resolution range the ordinary derived comparison preserves units
and composition, and changes of projective resolution yield actual
inverse vertices and homotopies in the intrinsic word mapping space.
The integral control uses the cover Z[1/2] × Z[1/3] over Z with
zero linear dual: multiplication by three preserves a nonzero
order-two class while multiplication by two kills it.
An enriched inverse and the localization/descent universal property
remain separate; the result is not for unbounded sources.

### Ordinary principal-parts coordinates and the dual operator algebra

The polynomial-line Weyl action for a scalar polynomial potential
agrees with actual finite-order transport on sections, with the
divided iterates and signed endpoint difference. Finite-order
principal-parts dual multiplication is identified with ordered
operator multiplication by using the actual three-point face maps.
The bounded multi-index basis, endpoints, truncations and ordered
faces extend to supplied finite polynomial and formally étale
charts; the dual product does not depend on that chart. The
rational controls distinguish moving coefficients from frozen
ones and total-order truncation from separate coordinate cutoffs.
The [rank-one source crosswalk](UPSTREAM-RANK-ONE-COMPARISON.md)
states the additional native action and coordinate-basis equations
needed on the external pin. No upstream theorem, arbitrary-scheme
gluing, derived comparison or representation-theoretic equivalence
is inferred here.

### Ordinary A₁ nilpotent cone and cotangent charts

`GLCJetMomentCharts` through `GLCJetPunctureTest` model the ordinary
SL₂ cotangent moment map over a characteristic-zero field using the
two affine charts of T*ℙ¹. The coordinate triples are
`(t, −X²t, −2Xt)` and `(−Y²s, s, 2Ys)`. They agree under `Y = 1/X`,
`s = −X²t`, and the Kähler derivation checks `s dY = t dX`. The vertex
ideal extends to the fiber-coordinate ideal on both charts.

The punctured cone is covered by `D(e)` and `D(f)`. Lean checks the
localized inverse ring maps, with recovered base coordinates
`−h/(2e)` and `h/(2f)`, on the actual common localization `D(ef)`.
The rational control evaluates the same cone point `(3, −12, −12)`
in both frames. Reversing the fiber sign or failing to invert the
base coordinate changes the answer.

`GLCJetOpenPull` through `GLCJetOpenTest` assemble an actual scheme
isomorphism, `puncturedMoment`, using Mathlib’s affine basic-open
pullback and open-cover gluing. The source is the explicit pushout
of the two nonzero cotangent charts, and the target is the vertex
complement as an open subscheme of the cone. Both chart round trips
are proved. The two different affine readings of the rational point
become the same map into the glued scheme. No identification with
a separately bundled intrinsic cotangent bundle, or result about
derived singular support, is asserted.

`GLCJetFullSpace` through `GLCJetFullTest` extend this to the full
explicit two-chart cotangent space and global moment morphism. Lean
checks both affine restrictions. The Cartesian vertex square proves
that the entire scheme fiber, not just its reduction or its field
points, is the glued zero section. The pullback to the punctured
cone recovers the earlier isomorphism. The zero-section base starts
as an explicit scheme gluing of two affine lines.

`GLCJetProjJoint` through `GLCJetProjPoint` identify the glued base
and vertex fiber over `Spec k` with Mathlib’s standard binary `Proj`.
The degree-zero overlap localization identifies the two ratios with
`X` and `1/X`. The rational regression checks `[1:2] = [1/2:1]` as
actual maps into this `Proj` and into the zero section, with the
wrong reciprocal excluded. Identification of the total space with
a separately constructed intrinsic cotangent bundle remains open.

### Moving coherent faces over a strict filtered apex family

`GLCStageSections` and `GLCStageReset` isolate an eventual-factorization
criterion with split observations. The application in `GLCStageFaces`
allows the incoming simplex itself to vary. The boundary lifting
comparison requires the exact square between terminal observation
and postcomposition; the colimit conclusion additionally uses
pointwise sections and eventual factorization. Transition maps need
not be monic.

The rational example reflects a nonzero track and then projects it
away. The two actual tracks score −1 and +1 before projection and
become equal as paths afterwards. The construction checks colimits
for the varying tetrahedra and their mixed triangle faces. The choice
of sections is not required or shown to be coherent across arbitrary
shape restrictions. No result on unrestricted compactness, arbitrary
coherent indexing or stable Ind is asserted.

`GLCFaceInitial` through `GLCFaceFailure` compare the actual restricted
sections on faces 013 and 023 of a tetrahedron. A common ambient
section induces the same edge-03 section along either route, and the
two maps agree as natural transformations of the filtered systems.
The terminal projection and the colimit comparison are retained.
The rational counterexample changes just the stage-one edge section
and breaks the first naturality square. It does not claim that an
unspecified choice operator would pick that incompatible section.

`GLCTerminalFace` through `GLCTerminalTest` extend this comparison
to the finite diagram of terminal-preserving faces. Restrictions
induced from one ambient selection satisfy identity and composition
laws. The three terminal triangles of a tetrahedron agree on their
pairwise edges and final vertex, as transformations of the actual
filtered families. The edge colimits, signed nonmonic control, and
independent-section counterexample remain visible in the consumer.

`GLCSwitchColimit` through `GLCSwitchTest` compare two different
ambient selections by observation followed by the other section.
These maps are actual natural transformations, commute with the
terminal-face restrictions, and give canonically inverse maps on
the existing filtered colimits. Section/reset homotopies commute
with the terminal faces at each stage and the round trips are
pointwise homotopic to the identity. Compatibility of the identity
homotopies simultaneously across faces and stages is not proved.

### Finite Amitsur windows and actual low-dimensional spheres

For a termwise projective source bounded above and a target bounded
below in degree `a`, the integer Hom comparison at total degree `d`
uses only the finite source window starting at `a − d − 1`. The
signed simultaneous reindexing and the comparison to the actual
translated nonnegative Amitsur word model are checked. Sufficient
lower bounds, upper bounds and signed origins give the same
comparison via the integer Hom complex. The chain-map square is
natural in both source and target. A genuinely nonsplit integral
cover detects raising the cutoff too far and omitting a reindexing
sign.

The based loop comparison uses actual 2-simplex witnesses. The
based 2-sphere comparison uses normalized tetrahedra, with the
four-face relation `[x] − [y] + [z] − [w] = 0`. Their class maps
identify with the corresponding normalized homology maps and
commute with sufficient window restriction. The integral controls
retain order-two classes, check actual simplices bounding their
doubles, and reject the excessive cutoff. These statements concern
the specified normalized word models, not topological realization,
unrestricted unbounded descent or a localization universal property.

### Ordinary type-A₁ incidence resolution

The two affine incidence quotients impose `im(N) ⊆ L ⊆ ker(N)` on
actual test rings. They identify with the earlier cotangent charts
and have their checked reciprocal-coordinate overlap. The resulting
incidence map is a closed immersion into the actual scheme product
of the nilpotent cone and standard ℙ¹ (and into the relative product
over the ground field). Factorization through a chart is equivalent
to killing its incidence ideal, also for rings with nilpotents.

For binary Proj over a field the reciprocal chart supplies the
valuative lift. Over a characteristic-zero field the resulting
moment map is proper, its explicit source is smooth of relative
dimension two, and both the puncture and its inverse image are
dense. Over that open the map is an isomorphism; the scheme-theoretic
vertex fiber is standard ℙ¹. The rational controls distinguish the
incorrect diagonal sign, although that sign still satisfies the
cone equation. These are ordinary type-A₁ statements, not a derived
or higher-rank Springer comparison.

The dual-number test separates scheme-theoretic image and actual incidence witnesses.
Both trace-zero square-zero matrices ε diag(1, −1) and ε E₁₂ reduce to the same
cone vertex. Only the second admits the displayed split line. The first satisfies
the public cone equation but cannot factor through either moment chart; its
incidence obstruction persists after nonzero flat base change. This does not change
the field-level projection statement and does not assert derived support.

### An abstract proof cut for the adjunction-unit argument

`GLCUnitCut` isolates a categorical step suggested by the field-point
argument in the Jordan–Anthropic formalization. A natural isomorphism
of the representable Hom functors determines an epimorphism whose
precomposition detects the original adjunction comparison. In a
pretriangulated category, if a chosen object generates the evaluated
object under the stated shifts, retracts and distinguished extensions,
Artinian shifted Hom spaces force that epimorphism to be invertible.
The lemma does not assume that the point right adjoint preserves
coproducts. The tests include a shifted signed rational map and a
noninvertible split epimorphism invisible to nonzero probes when the
generation hypothesis is absent.

This is independently checked on this repository’s pin. It is not a
replacement proof in the upstream Lean release. To use it there, the
actual point evaluation, compact generation and Artinian field-point
inputs have to instantiate the abstract hypotheses, and the dependency
change must be checked on the native theorem.

`GLCProofDependencyAudit` measures the transitive constants in a checked
declaration’s type and proof body separately from the owning module’s
transitive imports. It follows available theorem and opaque values,
reports missing constants, and does not infer that an unavailable body
is dependency-free. Its positive test checks two proofs of the same
statement with equal axiom sets and import closures, but different
proof dependencies. This is the measurement we intend to apply to the
native adapter after it elaborates; a shorter source file is not a
substitute for that comparison.

### A Noetherian variant of the unit criterion

`GLCUnitCutNoeth` gives an alternate finiteness argument for the preceding fibre criterion: the
shifted Hom modules may be Noetherian instead of Artinian. The fibre epimorphism
splits in the pretriangulated setting. Precomposition by the section is then a
surjective linear endomorphism, hence injective by Orzech's theorem. This supplies
surjectivity for precomposition by the epimorphism; the existing compact
generation and distinguished triangle argument then detects the vanishing
complement. The integer doubling regression exhibits why a bare injection on a
Noetherian module is not enough.

The variant is generic, with no colimit-preservation hypothesis on the point
right adjoint. This does not establish a dependency cut in the full
Jordan–Anthropic proof: its compact-image and geometric generation arguments
have separate coproduct-preservation inputs. It also does not instantiate the
criterion in the native Lean 4.33.1 model.


### Affine excess Tor at the upper infinitesimal point

`GLCJetTorComparison` and `GLCJetTorGeneration` calculate actual
Mathlib `Tor₁` for the upper infinitesimal point on both affine charts.
They find a full two-generator basis on each chart, compute the signed
transition with its factor of two, and glue the generated modules on the
reduced two-chart model to `𝒪(-1) ⊕ 𝒪(-1)`. The projective-resolution
comparison uses the affine rings of these charts.

This does not identify the resulting two-chart model with the homology sheaf
of an independently constructed global derived pullback. In particular it
does not establish a global derived or Jordan–Anthropic singular-support result.
