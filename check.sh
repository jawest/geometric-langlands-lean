#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
cat > "$tmp/Audit.lean" <<'LEAN'
import GLC1Torus
import GLC1TorusDescent
import GLC1TorusAssociated
import GLC1TorusComparison
import GLC1TorusRestriction
import GLC1TorusHorizontal
import GLC1TorusPunctured
import GLC1TorusDifferentials
import GLC1TorusLogarithmic
import GLC1TorusResidue
import GLC1TorusHalf
import GLC1LeftOrbit
import GLCEndpoint
import GLC1CompactLift
import GLCUnit
import GLCDetection
import GLC1CompactExtension
import GLCMappingSimplicialTests
import GLCMappingMoore
import GLCMappingHZero
import GLCMappingHZeroCategory
import GLCMappingHOne
import GLCMappingActions
import GLCMappingProduct
import GLCFreeSourceCompact
import GLCFieldCohomologyModel
import GLCFieldPerfect
import GLCFieldBasisCoproduct
import GLCCoproductCompactness
import GLCFieldCompactPerfect
import GLCDgComplexes
import GLCDgHZero
import GLCDgStrictCone
import GLCDgMappingCone
import GLCDgSourceCone
import GLCDgConeContractibility
import GLCDgConeExact
import GLCFieldDgLocalization
import GLCDgMappingInvariance
import GLCDgMappingShift
import GLCDgShiftFunctor
import GLCDgShiftComposition
import GLCDgMappingBiprod
import GLCAffineOperator
import GLCAffineLineStalk
import GLCAmitsur
import GLCAmitsurModule
import GLCAmitsurHom
import GLCAmitsurIso
import GLCAmitsurCoaction
import GLCAmitsurEffective
import GLCAmitsurRoundTrip
import GLCAmitsurOverlap
import GLCAmitsurTriple
import GLCAmitsurOverlapConverse
import GLCAmitsurOverlapRing
import GLCAffineOverlapScheme
import GLCAffineOverlapModule
import GLCAffineOverlapSwap
import GLCAffineCechTransition
import GLCAffinePairing
import GLCAffineFiniteProjective
import GLCFaithfulContraction
import GLCRankOneContraction
import GLCRankOneFiber
import GLCRankOneOpen
import GLCRankOneInvariantPairing
import GLCRankOneUnitCocycle
import GLCRankOneFrameChange
import GLCRankOneGauge
import GLCRankOneHom
import GLCRankOneIso
import GLCRankOneFramedObject
import GLCRankOneTensor
import GLCAffineTildeMap
import GLCAffineTildeSheafMap
import GLCAffineTildeFunctor
import GLCAffineTildeUnit
import GLCSchemeModulePullback
import GLCSchemeModuleScalar
import GLCSchemeFrameChange
import GLCAffineFramedBaseChange
import GLCAffineLocalizedBaseChange
import GLCAffineTildeBaseChangeMap
import GLCAffineTildeBaseChangeAgreement
import GLCAffineStalkTensor
import GLCAffineTildeHomUnique
import GLCAffineTildeLocalQuotient
import GLCAffineTildeQuotientOverlap
import GLCAffineTildeQuotientGluing
import GLCAffineTildeQuotientAdd
import GLCAffineTildeQuotientSMul
import GLCAffineTildeFromGlobal
import GLCAffineTildeHomEquiv
import GLCAffinePushGlobal
import GLCAffinePullbackHom
import GLCAffinePullbackNatural
import GLCSchemeModuleComposition
import GLCAffinePullbackTower
import GLCAffinePullbackCoherence
import GLCAffinePullbackTowerPaths
import GLCAffineReuse
import GLCAffineCechSheaf
import GLCAffineTripleOverlap
import GLCAffineTripleSheaf
import GLCAffineTripleScalar
import GLCAffineTripleFirstTower
import GLCAffineTripleSecondTower
import GLCAffineTripleFace13
import GLCAffineTripleFace23
import GLCAffineTransportedTransition
import GLCAffineCechFace12Model
import GLCAffineCechOtherFaceModels
import GLCAffineCechAlignmentTools
import GLCAmitsurCechGenerators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.MvPolynomial.Basic
open CategoryTheory
set_option warningAsError true
#print axioms GLCAffineStalkTensor.tensorAtPrime
#print axioms GLCAffineStalkTensor.tensorAtPrime_tmul
#print axioms GLCAffineStalkTensor.StalkSource
#print axioms GLCAffineStalkTensor.unitTensor
#print axioms GLCAffineStalkTensor.stalkTensor
#print axioms GLCAffineStalkTensor.stalkTensor_numerator
#print axioms GLCAffineStalkTensor.stalkTensor_one
#print axioms GLCAffineTildeHomUnique.numerator
#print axioms GLCAffineTildeHomUnique.hom_ext_of_numerator
#print axioms GLCAffineTildeLocalQuotient.globalRingMap
#print axioms GLCAffineTildeLocalQuotient.Global
#print axioms GLCAffineTildeLocalQuotient.localNumerator
#print axioms GLCAffineTildeLocalQuotient.localNumerator_res
#print axioms GLCAffineTildeLocalQuotient.restrict_scalar
#print axioms GLCAffineTildeLocalQuotient.localNumerator_smul
#print axioms GLCAffineTildeLocalQuotient.scalar_isUnit
#print axioms GLCAffineTildeLocalQuotient.quotient
#print axioms GLCAffineTildeLocalQuotient.scalar_quotient
#print axioms GLCAffineTildeLocalQuotient.quotient_eq_iff
#print axioms GLCAffineTildeLocalQuotient.quotient_res
#print axioms GLCAffineTildeLocalQuotient.quotient_smul
#print axioms GLCAffineTildeQuotientOverlap.quotient_eq_of_cross
#print axioms GLCAffineTildeQuotientOverlap.quotient_eq_of_fibers
#print axioms GLCAffineTildeQuotientOverlap.quotient_eq_of_const
#print axioms GLCAffineTildeQuotientGluing.Chart
#print axioms GLCAffineTildeQuotientGluing.chart_cover
#print axioms GLCAffineTildeQuotientGluing.Chart.shrink
#print axioms GLCAffineTildeQuotientGluing.Chart.lift
#print axioms GLCAffineTildeQuotientGluing.existsUnique_onCharts
#print axioms GLCAffineTildeQuotientGluing.onSections
#print axioms GLCAffineTildeQuotientGluing.onSections_chart
#print axioms GLCAffineTildeQuotientGluing.onSections_const
#print axioms GLCAffineTildeQuotientGluing.onSections_res
#print axioms GLCAffineTildeQuotientAdd.denom_mul
#print axioms GLCAffineTildeQuotientAdd.const_add
#print axioms GLCAffineTildeQuotientAdd.localNumerator_add
#print axioms GLCAffineTildeQuotientAdd.quotient_add
#print axioms GLCAffineTildeQuotientAdd.onSections_add
#print axioms GLCAffineTildeQuotientSMul.sectionFraction
#print axioms GLCAffineTildeQuotientSMul.const_smul
#print axioms GLCAffineTildeQuotientSMul.quotient_smul_fraction
#print axioms GLCAffineTildeQuotientSMul.onSections_smul
#print axioms GLCAffineTildeFromGlobal.fromGlobal
#print axioms GLCAffineTildeFromGlobal.fromGlobal_fraction
#print axioms GLCAffineTildeFromGlobal.fromGlobal_numerator
#print axioms GLCAffineTildeHomEquiv.numeratorMap
#print axioms GLCAffineTildeHomEquiv.globalMap
#print axioms GLCAffineTildeHomEquiv.evaluate
#print axioms GLCAffineTildeHomEquiv.evaluate_apply
#print axioms GLCAffineTildeHomEquiv.homEquiv
#print axioms GLCAffineTildeHomEquiv.homEquiv_naturality
#print axioms GLCAffineTildeHomEquiv.homEquiv_apply
#print axioms GLCAffineTildeHomEquiv.homEquiv_naturality_source
#print axioms GLCAffinePushGlobal.app_top_const
#print axioms GLCAffinePushGlobal.pushGlobal
#print axioms GLCAffinePushGlobal.pushGlobal_apply
#print axioms GLCAffinePushGlobal.pushGlobal_natural
#print axioms GLCAffinePullbackHom.pushGlobalHom
#print axioms GLCAffinePullbackHom.pushGlobalHom_apply
#print axioms GLCAffinePullbackHom.tensorHom
#print axioms GLCAffinePullbackHom.tensorHom_apply
#print axioms GLCAffinePullbackHom.compareHom
#print axioms GLCAffinePullbackHom.toPush_numerator
#print axioms GLCAffinePullbackHom.compareHom_apply
#print axioms GLCAffinePullbackHom.pullToTensor_isIso
#print axioms GLCAffinePullbackNatural.tensorFunctor
#print axioms GLCAffinePullbackNatural.tensorFunctor_tmul
#print axioms GLCAffinePullbackNatural.toPush_natural
#print axioms GLCAffinePullbackNatural.pullToTensor_natural
#print axioms GLCAffinePullbackNatural.pullToTensorNatIso
#print axioms GLCAffinePullbackNatural.pullToTensorNatIso_hom_app
#print axioms GLCSchemeModuleComposition.pushCompIso
#print axioms GLCSchemeModuleComposition.pushCompIso_app
#print axioms GLCSchemeModuleComposition.schemeAdj
#print axioms GLCSchemeModuleComposition.pullCompIso
#print axioms GLCSchemeModuleComposition.pullCompIso_homEquiv
#print axioms GLCAffinePullbackTower.pullAlong
#print axioms GLCAffinePullbackTower.pushAlong
#print axioms GLCAffinePullbackTower.pullAlong_transpose
#print axioms GLCAffinePullbackTower.pushAlong_top
#print axioms GLCAffinePullbackTower.specTower
#print axioms GLCAffinePullbackTower.cancelTensor
#print axioms GLCAffinePullbackTower.cancelTensor_tmul
#print axioms GLCAffinePullbackTower.cancelTensor_natural
#print axioms GLCAffinePullbackTower.cancelTensorNatIso
#print axioms GLCAffinePullbackCoherence.topApply
#print axioms GLCAffinePullbackCoherence.top_iter
#print axioms GLCAffinePullbackCoherence.iterated_pull_transpose
#print axioms GLCAffinePullbackTowerPaths.direct_numerator
#print axioms GLCAffinePullbackTowerPaths.iterated_numerator
#print axioms GLCAffinePullbackTowerPaths.transposes_equal
#print axioms GLCAffinePullbackTowerPaths.tower_path
#print axioms GLCAffineReuse.evalGlobal
#print axioms GLCAffineReuse.evalGlobal_naturality
#print axioms GLCAffineReuse.hom_ext_of_globalMap
#print axioms GLCAffineReuse.epi_of_globalMap_surjective
#print axioms GLCAffineReuse.epi_evalGlobal_tilde
#print axioms GLCAffineReuse.localized_of_square
#print axioms GLCAffineReuse.localized_iff_of_square
#print axioms GLCAffineReuse.moduleOn
#print axioms GLCAffineReuse.restrictOn
#print axioms GLCAffineReuse.isoOn
#print axioms GLCAffineReuse.localizes_basicOpen_iff
#print axioms GLCAffineCechSheaf.firstPullIso
#print axioms GLCAffineCechSheaf.secondPullIso
#print axioms GLCAffineCechSheaf.cechSheafIso
#print axioms GLCAffineCechSheaf.cechSheafIso_conjugate
#print axioms GLCAffineCechSheaf.cechSheafIso_fraction
#print axioms GLCAffineTripleOverlap.ring₁₂
#print axioms GLCAffineTripleOverlap.ring₁₃
#print axioms GLCAffineTripleOverlap.ring₂₃
#print axioms GLCAffineTripleOverlap.ring₁₂_tmul
#print axioms GLCAffineTripleOverlap.ring₁₃_tmul
#print axioms GLCAffineTripleOverlap.ring₂₃_tmul
#print axioms GLCAffineTripleOverlap.pair₁₂
#print axioms GLCAffineTripleOverlap.pair₁₃
#print axioms GLCAffineTripleOverlap.pair₂₃
#print axioms GLCAffineTripleOverlap.point₃
#print axioms GLCAffineTripleOverlap.pair₁₃_first
#print axioms GLCAffineTripleOverlap.pair₂₃_first
#print axioms GLCAffineTripleOverlap.pair₁₃_second
#print axioms GLCAffineTripleOverlap.pair₂₃_second
#print axioms GLCAffineTripleOverlap.triple_isPullback
#print axioms GLCAffineTripleOverlap.tripleIso
#print axioms GLCAffineTripleOverlap.tripleIso_hom_fst
#print axioms GLCAffineTripleOverlap.tripleIso_hom_snd
#print axioms GLCAffineTripleSheaf.transportPair
#print axioms GLCAffineTripleSheaf.transportPair_conjugate
#print axioms GLCAffineTripleSheaf.transition₁₂
#print axioms GLCAffineTripleSheaf.transition₁₃
#print axioms GLCAffineTripleSheaf.transition₂₃
#print axioms GLCAffineTripleSheaf.viaMiddle
#print axioms GLCAffineTripleSheaf.viaMiddle_hom
#print axioms GLCAffineTripleSheaf.transition₁₃_conjugate
#print axioms GLCAffineTripleSheaf.transition₂₃_conjugate
#print axioms GLCAffineTripleScalar.Slot
#print axioms GLCAffineTripleScalar.insertion
#print axioms GLCAffineTripleScalar.insertion_first
#print axioms GLCAffineTripleScalar.insertion_second
#print axioms GLCAffineTripleScalar.insertion_third
#print axioms GLCAffineTripleScalar.SlotRing
#print axioms GLCAffineTripleScalar.slot_algebraMap
#print axioms GLCAffineTripleScalar.endpoint
#print axioms GLCAffineTripleScalar.endpoint_eq_spec
#print axioms GLCAffineTripleScalar.endpointIso
#print axioms GLCAffineTripleScalar.endpoint_numerator
#print axioms GLCAffineTripleFirstTower.face₁₂Algebra
#print axioms GLCAffineTripleFirstTower.firstTower
#print axioms GLCAffineTripleFirstTower.face₁₂_algebraMap
#print axioms GLCAffineTripleFirstTower.face₁₂_eq_spec
#print axioms GLCAffineTripleFirstTower.first_eq_spec
#print axioms GLCAffineTripleFirstTower.firstPullAlong
#print axioms GLCAffineTripleFirstTower.cancel_first_numerator
#print axioms GLCAffineTripleFirstTower.cancel_first_sheaf_numerator
#print axioms GLCAffineTripleFirstTower.viaFacePush
#print axioms GLCAffineTripleFirstTower.viaFacePull
#print axioms GLCAffineTripleFirstTower.viaFacePull_transpose
#print axioms GLCAffineTripleFirstTower.directFacePush
#print axioms GLCAffineTripleFirstTower.viaFacePush_numerator
#print axioms GLCAffineTripleFirstTower.firstFaceViaPull_eq
#print axioms GLCAffineTripleFirstTower.firstFacePullbackComparison
#print axioms GLCAffineTripleSecondTower.SecondFaceRing
#print axioms GLCAffineTripleSecondTower.faceRing
#print axioms GLCAffineTripleSecondTower.rightAlgebra
#print axioms GLCAffineTripleSecondTower.faceAlgebra
#print axioms GLCAffineTripleSecondTower.secondTower
#print axioms GLCAffineTripleSecondTower.second_eq_spec
#print axioms GLCAffineTripleSecondTower.face_eq_spec
#print axioms GLCAffineTripleSecondTower.right_algebraMap
#print axioms GLCAffineTripleSecondTower.secondFacePullbackComparison
#print axioms GLCAffineTripleFace13.Leg.slot
#print axioms GLCAffineTripleFace13.FaceRing
#print axioms GLCAffineTripleFace13.TripleRing
#print axioms GLCAffineTripleFace13.insertionAtFace
#print axioms GLCAffineTripleFace13.faceCommRing
#print axioms GLCAffineTripleFace13.tripleCommRing
#print axioms GLCAffineTripleFace13.legAlgebra
#print axioms GLCAffineTripleFace13.faceAlgebra
#print axioms GLCAffineTripleFace13.endpointAlgebra
#print axioms GLCAffineTripleFace13.scalarTower
#print axioms GLCAffineTripleFace13.projection
#print axioms GLCAffineTripleFace13.projection_eq_spec
#print axioms GLCAffineTripleFace13.face_eq_spec
#print axioms GLCAffineTripleFace13.endpoint_eq_spec
#print axioms GLCAffineTripleFace13.face13PullbackComparison
#print axioms GLCAffineTripleFace23.slot
#print axioms GLCAffineTripleFace23.FaceRing
#print axioms GLCAffineTripleFace23.TripleRing
#print axioms GLCAffineTripleFace23.faceCommRing
#print axioms GLCAffineTripleFace23.tripleCommRing
#print axioms GLCAffineTripleFace23.legAlgebra
#print axioms GLCAffineTripleFace23.faceAlgebra
#print axioms GLCAffineTripleFace23.endpointAlgebra
#print axioms GLCAffineTripleFace23.scalarTower
#print axioms GLCAffineTripleFace23.projection
#print axioms GLCAffineTripleFace23.projection_eq_spec
#print axioms GLCAffineTripleFace23.face_eq_spec
#print axioms GLCAffineTripleFace23.endpoint_eq_spec
#print axioms GLCAffineTripleFace23.face23PullbackComparison
#print axioms GLCAffineTransportedTransition.commute_of_routes
#print axioms GLCAffineTransportedTransition.transported_transition
#print axioms GLCAffineCechFace12Model.iteratedEndpoint
#print axioms GLCAffineCechFace12Model.iteratedEndpoint_route
#print axioms GLCAffineCechFace12Model.iterated_transition
#print axioms GLCAffineCechFace12Model.face12Algebra
#print axioms GLCAffineCechFace12Model.face12Extension
#print axioms GLCAffineCechFace12Model.pair12_eq_spec
#print axioms GLCAffineCechFace12Model.leftModel
#print axioms GLCAffineCechFace12Model.rightModel
#print axioms GLCAffineCechFace12Model.transition12_model
#print axioms GLCAffineCechFace12Model.transition12_conjugate
#print axioms GLCAffineCechFace13Model.face13Algebra
#print axioms GLCAffineCechFace13Model.face13Extension
#print axioms GLCAffineCechFace13Model.pair13_eq_spec
#print axioms GLCAffineCechFace13Model.leftModel
#print axioms GLCAffineCechFace13Model.rightModel
#print axioms GLCAffineCechFace13Model.transition13_model
#print axioms GLCAffineCechFace13Model.transition13_conjugate
#print axioms GLCAffineCechFace23Model.face23Algebra
#print axioms GLCAffineCechFace23Model.face23Extension
#print axioms GLCAffineCechFace23Model.pair23_eq_spec
#print axioms GLCAffineCechFace23Model.leftModel
#print axioms GLCAffineCechFace23Model.rightModel
#print axioms GLCAffineCechFace23Model.transition23_model
#print axioms GLCAffineCechFace23Model.transition23_conjugate
#print axioms GLCAffineCechAlignmentTools.change_models
#print axioms GLCAffineCechAlignmentTools.cocycle_iff_model
#print axioms GLCAmitsurCechGenerators.insertMiddle
#print axioms GLCAmitsurCechGenerators.insertMiddle_tmul
#print axioms GLCAmitsurCechGenerators.inner_insertMiddle
#print axioms GLCAmitsurCechGenerators.inner_insertMiddle_rho
#print axioms GLCAmitsurCechGenerators.cech_unit_generator_two_routes
#print axioms GLCAffineTildeBaseChangeAgreement.toPush_frame
#print axioms GLCAffineTildeBaseChangeAgreement.pullToTensor_eq_baseChange
#print axioms GLCAffineTildeBaseChangeAgreement.pullToTensor_isIso_of_frame
#print axioms GLCAffineTildeBaseChangeMap.onSections
#print axioms GLCAffineTildeBaseChangeMap.onSectionsLinear
#print axioms GLCAffineTildeBaseChangeMap.toPush
#print axioms GLCAffineTildeBaseChangeMap.toPush_fraction
#print axioms GLCAffineTildeBaseChangeMap.pullToTensor
#print axioms GLCAffineTildeBaseChangeMap.pullToTensor_transpose
#print axioms GLCAffineLocalizedBaseChange.numerator
#print axioms GLCAffineLocalizedBaseChange.denom
#print axioms GLCAffineLocalizedBaseChange.atPrime
#print axioms GLCAffineLocalizedBaseChange.atPrime_numerator
#print axioms GLCAffineLocalizedBaseChange.atPrime_fraction
#print axioms GLCAffineLocalizedBaseChange.localScalars
#print axioms GLCAffineLocalizedBaseChange.atPrime_local_smul
#print axioms GLCAffineFramedBaseChange.tensorFrame
#print axioms GLCAffineFramedBaseChange.tensorFrame_tmul
#print axioms GLCAffineFramedBaseChange.tensorFrame_symm_one
#print axioms GLCAffineFramedBaseChange.transition_tensorFrame
#print axioms GLCAffineFramedBaseChange.baseChange
#print axioms GLCAffineFramedBaseChange.baseChange_hom_frame
#print axioms GLCAffineFramedBaseChange.baseChange_independent
#print axioms GLCAffineFramedBaseChange.baseChange_inv_fraction
#print axioms GLCSchemeFrameChange.transition
#print axioms GLCSchemeFrameChange.frame_onGlobal
#print axioms GLCSchemeFrameChange.frameIso_transition
#print axioms GLCSchemeFrameChange.frameIso_change
#print axioms GLCSchemeFrameChange.pullFrame_change
#print axioms GLCSchemeFrameChange.pullFrame_transition
#print axioms GLCSchemeModuleScalar.scalar
#print axioms GLCSchemeModuleScalar.scalar_app
#print axioms GLCSchemeModuleScalar.scalar_atOne
#print axioms GLCSchemeModuleScalar.toPushUnit_scalar
#print axioms GLCSchemeModuleScalar.pullUnitIso_scalar
#print axioms GLCSchemeModuleScalar.pullUnitIso_specScalar
#print axioms GLCSchemeModulePullback.ringMap
#print axioms GLCSchemeModulePullback.push_isRightAdjoint
#print axioms GLCSchemeModulePullback.toPushUnit
#print axioms GLCSchemeModulePullback.toPushUnit_app
#print axioms GLCSchemeModulePullback.toPushUnit_specFraction
#print axioms GLCSchemeModulePullback.sectionsTop
#print axioms GLCSchemeModulePullback.pushTop
#print axioms GLCSchemeModulePullback.unitAdjointEquiv
#print axioms GLCSchemeModulePullback.unitAdjointEquiv_comp
#print axioms GLCSchemeModulePullback.pullUnitIso
#print axioms GLCSchemeModulePullback.pullUnitIso_transpose
#print axioms GLCSchemeModulePullback.pullFrame
#print axioms GLCAffineTildeUnit.atPrime
#print axioms GLCAffineTildeUnit.atPrime_numerator
#print axioms GLCAffineTildeUnit.atPrime_chart
#print axioms GLCAffineTildeUnit.atPrime_fraction
#print axioms GLCAffineTildeUnit.atPrime_local_smul
#print axioms GLCAffineTildeUnit.sections
#print axioms GLCAffineTildeUnit.sheafIso
#print axioms GLCAffineTildeUnit.sheafIso_fraction
#print axioms GLCAffineTildeUnit.frameIso
#print axioms GLCAffineTildeUnit.frameIso_fraction
#print axioms GLCAffineTildeFunctor.atPoint_id
#print axioms GLCAffineTildeFunctor.atPoint_comp
#print axioms GLCAffineTildeFunctor.tildeFunctor
#print axioms GLCAffineTildeFunctor.sheafIso
#print axioms GLCAffineTildeFunctor.sheafIso_const
#print axioms GLCAffineTildeFunctor.stalkIso_natural
#print axioms GLCAffineTildeSheafMap.atPoint_mk
#print axioms GLCAffineTildeSheafMap.atPoint_local_smul
#print axioms GLCAffineTildeSheafMap.onSheafSections
#print axioms GLCAffineTildeSheafMap.sheafMap
#print axioms GLCAffineTildeSheafMap.sheafMap_app
#print axioms GLCAffineTildeMap.atPoint
#print axioms GLCAffineTildeMap.onSections
#print axioms GLCAffineTildeMap.onSections_apply
#print axioms GLCAffineTildeMap.onSections_res
#print axioms GLCAffineTildeMap.tildeMap
#print axioms GLCAffineTildeMap.onSections_toOpen
#print axioms GLCAffineTildeMap.onSections_const
#print axioms GLCAffineTildeMap.tildeMap_germ
#print axioms GLCRankOneTensor.product
#print axioms GLCRankOneTensor.product_coeff
#print axioms GLCRankOneTensor.invariantProduct
#print axioms GLCRankOneTensor.invariantProduct_val
#print axioms GLCRankOneTensor.tensorMap
#print axioms GLCRankOneTensor.tensorMap_tmul
#print axioms GLCRankOneTensor.upstairs
#print axioms GLCRankOneTensor.recover_tensorMap
#print axioms GLCRankOneTensor.tensorMap_bijective
#print axioms GLCRankOneTensor.tensorIso
#print axioms GLCRankOneTensor.tensorIso_tmul
#print axioms GLCRankOneFramedObject.framedDatum
#print axioms GLCRankOneFramedObject.framedCocycle
#print axioms GLCRankOneFramedObject.framedCocycle_datum
#print axioms GLCRankOneFramedObject.framedCocycle_rho_tmul
#print axioms GLCRankOneFramedObject.frame_preserves
#print axioms GLCRankOneFramedObject.inverseFrame_preserves
#print axioms GLCRankOneFramedObject.baseRecovery
#print axioms GLCRankOneFramedObject.baseRecovery_val
#print axioms GLCRankOneFramedObject.recover_baseRecovery
#print axioms GLCRankOneIso.scalar_id
#print axioms GLCRankOneIso.framedMap_comp
#print axioms GLCRankOneIso.scalar_comp
#print axioms GLCRankOneIso.unitOfIso
#print axioms GLCRankOneIso.unitOfIso_val
#print axioms GLCRankOneIso.isoEquiv
#print axioms GLCRankOneIso.reframe_eq_of_compatible
#print axioms GLCRankOneIso.nonempty_iso_iff_reframe
#print axioms GLCRankOneHom.framedMap
#print axioms GLCRankOneHom.framedMap_recover
#print axioms GLCRankOneHom.framedMap_invariant
#print axioms GLCRankOneHom.scalar
#print axioms GLCRankOneHom.framedMap_scalar
#print axioms GLCRankOneHom.framedMap_intertwines
#print axioms GLCRankOneHom.scalar_compatible
#print axioms GLCRankOneHom.invariantMap_scalar
#print axioms GLCRankOneHom.scalar_invariantMap
#print axioms GLCRankOneHom.homEquiv
#print axioms GLCRankOneGauge.coboundary
#print axioms GLCRankOneGauge.coboundary_val
#print axioms GLCRankOneGauge.coboundary_one
#print axioms GLCRankOneGauge.coboundary_mul
#print axioms GLCRankOneGauge.coboundary_cocycle
#print axioms GLCRankOneGauge.reframe
#print axioms GLCRankOneGauge.reframe_coeff
#print axioms GLCRankOneGauge.reframe_one
#print axioms GLCRankOneGauge.reframe_mul
#print axioms GLCRankOneGauge.reframe_inverse
#print axioms GLCRankOneGauge.reframe_compatible
#print axioms GLCRankOneGauge.reframeIso
#print axioms GLCRankOneGauge.reframeIso_val
#print axioms GLCRankOneGauge.reframeIso_mul_val
#print axioms GLCRankOneFrameChange.Compatible
#print axioms GLCRankOneFrameChange.invariantMap
#print axioms GLCRankOneFrameChange.invariantMap_val
#print axioms GLCRankOneFrameChange.compatible_inverse
#print axioms GLCRankOneFrameChange.invariantEquiv
#print axioms GLCRankOneFrameChange.invariantEquiv_val
#print axioms GLCRankOneFrameChange.invariantEquiv_symm_val
#print axioms GLCRankOneFrameChange.recover_invariantMap
#print axioms GLCRankOneUnitCocycle.collapse
#print axioms GLCRankOneUnitCocycle.collapse_tmul
#print axioms GLCRankOneUnitCocycle.collapse_face12
#print axioms GLCRankOneUnitCocycle.collapse_face23
#print axioms GLCRankOneUnitCocycle.collapse_face13
#print axioms GLCRankOneUnitCocycle.coefficient_normalized
#print axioms GLCRankOneUnitCocycle.coefficient_cocycle
#print axioms GLCRankOneUnitCocycle.coefficient_mul_swap
#print axioms GLCRankOneUnitCocycle.ofDatum
#print axioms GLCRankOneUnitCocycle.ofDatum_coefficient
#print axioms GLCRankOneUnitCocycle.ofDatum_inverse_coefficient
#print axioms GLCRankOneUnitCocycle.datum_ofDatum
#print axioms GLCRankOneUnitCocycle.ofDatum_datum
#print axioms GLCRankOneUnitCocycle.cocycleEquivDatum
#print axioms GLCRankOneUnitCocycle.face12
#print axioms GLCRankOneUnitCocycle.face13
#print axioms GLCRankOneUnitCocycle.face23
#print axioms GLCRankOneUnitCocycle.diagonal
#print axioms GLCRankOneUnitCocycle.face12_tmul
#print axioms GLCRankOneUnitCocycle.face13_tmul
#print axioms GLCRankOneUnitCocycle.face23_tmul
#print axioms GLCRankOneUnitCocycle.diagonal_tmul
#print axioms GLCRankOneUnitCocycle.Cocycle
#print axioms GLCRankOneUnitCocycle.datum
#print axioms GLCRankOneUnitCocycle.datum_rho
#print axioms GLCRankOneUnitCocycle.datum_rho_one
#print axioms GLCRankOneUnitCocycle.inverse
#print axioms GLCRankOneUnitCocycle.invariant_chart_cover
#print axioms GLCRankOneInvariantPairing.rho_mul_coefficient
#print axioms GLCRankOneInvariantPairing.product_equalizes
#print axioms GLCRankOneInvariantPairing.existsUnique_product
#print axioms GLCRankOneInvariantPairing.multiplicationPairing
#print axioms GLCRankOneInvariantPairing.multiplicationPairing_tmul
#print axioms GLCRankOneInvariantPairing.multiplicationPairing_compatible
#print axioms GLCRankOneInvariantPairing.invariant_chart_cover
#print axioms GLCRankOneOpen.chartOfUnit
#print axioms GLCRankOneOpen.chartOfUnit_apply
#print axioms GLCRankOneOpen.chartAway
#print axioms GLCRankOneOpen.chartAway_tmul
#print axioms GLCRankOneOpen.exists_coordinate_notMem
#print axioms GLCRankOneOpen.exists_chart_cover
#print axioms GLCRankOneOpen.exists_chart_cover_of_compatible
#print axioms GLCRankOneFiber.extendPairingEquiv
#print axioms GLCRankOneFiber.extendPairingEquiv_toLinearMap
#print axioms GLCRankOneFiber.field_finranks
#print axioms GLCRankOneFiber.descendPairingEquiv
#print axioms GLCRankOneFiber.field_finranks_of_compatible
#print axioms GLCRankOneFiber.residue_finranks_of_compatible
#print axioms GLCRankOneContraction.contract_apply_of_generator
#print axioms GLCRankOneContraction.contract_apply_of_chart
#print axioms GLCRankOneContraction.contract_inverse_one
#print axioms GLCRankOneContraction.finite_projective_of_rankOne_chart
#print axioms GLCFaithfulContraction.extendCoevaluation
#print axioms GLCFaithfulContraction.extendCoevaluation_tmul
#print axioms GLCFaithfulContraction.pairing_extendCoevaluation
#print axioms GLCFaithfulContraction.contract_extend
#print axioms GLCFaithfulContraction.contract_eq_id_iff_extend
#print axioms GLCFaithfulContraction.finite_projective_of_extend_contract_eq_id
#print axioms GLCFaithfulContraction.extend_descended_coevaluation
#print axioms GLCFaithfulContraction.finite_projective_of_perfect_pairing
#print axioms GLCAffineFiniteProjective.contract
#print axioms GLCAffineFiniteProjective.contract_tmul
#print axioms GLCAffineFiniteProjective.exists_sum_tmul
#print axioms GLCAffineFiniteProjective.exists_finite_factorization
#print axioms GLCAffineFiniteProjective.finite_projective_of_contract_eq_id
#print axioms GLCAffinePairing.tensorCompare
#print axioms GLCAffinePairing.tensorCompare_tmul
#print axioms GLCAffinePairing.tensorCompare_symm_tmul
#print axioms GLCAffinePairing.extendPairing
#print axioms GLCAffinePairing.extendPairing_tmul
#print axioms GLCAffinePairing.bijective_extendPairing_iff
#print axioms GLCAffinePairing.normalize
#print axioms GLCAffinePairing.Compatible
#print axioms GLCAffinePairing.normalize_extendPairing
#print axioms GLCAffinePairing.compatible_extendPairing
#print axioms GLCAffinePairing.descendPairing
#print axioms GLCAffinePairing.extend_descendPairing
#print axioms GLCAffinePairing.descend_extendPairing
#print axioms GLCAffinePairing.bijective_descendPairing_iff
#print axioms GLCAffineCechTransition.LeftExtension
#print axioms GLCAffineCechTransition.leftTmul
#print axioms GLCAffineCechTransition.leftEquiv
#print axioms GLCAffineCechTransition.cechTransition
#print axioms GLCAffineCechTransition.cechTransition_apply
#print axioms GLCAffineCechTransition.leftEquiv_tmul
#print axioms GLCAffineCechTransition.cechTransition_unit
#print axioms GLCAffineCechTransition.cechTransition_diagonal_tmul
#print axioms GLCAffineOverlapSwap.ringSwap
#print axioms GLCAffineOverlapSwap.ringSwap_tmul
#print axioms GLCAffineOverlapSwap.extensionSwap
#print axioms GLCAffineOverlapSwap.extensionSwap_tmul
#print axioms GLCAffineOverlapSwap.extensionSwap_symm_tmul
#print axioms GLCAffineOverlapModule.RightRing
#print axioms GLCAffineOverlapModule.rightRing_algebraMap
#print axioms GLCAffineOverlapModule.RightModule
#print axioms GLCAffineOverlapModule.rightMap
#print axioms GLCAffineOverlapModule.rightMap_tmul
#print axioms GLCAffineOverlapModule.rightEquiv
#print axioms GLCAffineOverlapModule.rightEquiv_tmul
#print axioms GLCAffineOverlapModule.rightEquiv_symm_tmul
#print axioms GLCAffineOverlapScheme.cover
#print axioms GLCAffineOverlapScheme.first
#print axioms GLCAffineOverlapScheme.second
#print axioms GLCAffineOverlapScheme.isPullback
#print axioms GLCAffineOverlapScheme.overlapIso
#print axioms GLCAffineOverlapScheme.overlapIso_inv_fst
#print axioms GLCAffineOverlapScheme.overlapIso_inv_snd
#print axioms GLCAffineOverlapScheme.swap
#print axioms GLCAffineOverlapScheme.swap_first
#print axioms GLCAffineOverlapScheme.swap_second
#print axioms GLCAffineOverlapScheme.diagonal
#print axioms GLCAffineOverlapScheme.diagonal_compare
#print axioms GLCAffineOverlapScheme.action_first
#print axioms GLCAffineOverlapScheme.action_second
#print axioms GLCAmitsurOverlapRing.action
#print axioms GLCAmitsurOverlapRing.overlapModule
#print axioms GLCAmitsurOverlapRing.action_tmul_tmul
#print axioms GLCAmitsurOverlapRing.action_tmul
#print axioms GLCAmitsurOverlapRing.swapRing
#print axioms GLCAmitsurOverlapRing.swapRing_tmul
#print axioms GLCAmitsurOverlapRing.transition_action
#print axioms GLCAmitsurOverlapRing.semilinear
#print axioms GLCAmitsurOverlapRing.semilinear_apply
#print axioms GLCAmitsurOverlapRing.semilinear_involutive
#print axioms GLCAmitsurOverlapConverse.Overlap
#print axioms GLCAmitsurOverlapConverse.rho
#print axioms GLCAmitsurOverlapConverse.rho_apply
#print axioms GLCAmitsurOverlapConverse.inner_swap
#print axioms GLCAmitsurOverlapConverse.toCoaction
#print axioms GLCAmitsurOverlapConverse.ofCoaction
#print axioms GLCAmitsurOverlapConverse.toCoaction_ofCoaction_rho
#print axioms GLCAmitsurOverlapConverse.ofCoaction_toCoaction_map
#print axioms GLCAmitsurOverlapConverse.toCoaction_ofCoaction
#print axioms GLCAmitsurOverlapConverse.ofCoaction_toCoaction
#print axioms GLCAmitsurOverlapConverse.coactionEquiv
#print axioms GLCAmitsurOverlapConverse.overlap_involutive
#print axioms GLCAmitsurOverlapConverse.Overlap.map
#print axioms GLCAmitsurOverlapConverse.Overlap.left
#print axioms GLCAmitsurOverlapConverse.Overlap.right
#print axioms GLCAmitsurOverlapConverse.Overlap.diagonal
#print axioms GLCAmitsurOverlapConverse.Overlap.braid
#print axioms GLCAmitsurTriple.counit_rightScalar
#print axioms GLCAmitsurTriple.counit_transition
#print axioms GLCAmitsurTriple.swap
#print axioms GLCAmitsurTriple.inner
#print axioms GLCAmitsurTriple.swap_tmul
#print axioms GLCAmitsurTriple.inner_tmul
#print axioms GLCAmitsurTriple.swap_unit
#print axioms GLCAmitsurTriple.inner_swap_unit
#print axioms GLCAmitsurTriple.braid_unit
#print axioms GLCAmitsurTriple.middle
#print axioms GLCAmitsurTriple.last
#print axioms GLCAmitsurTriple.middle_tmul
#print axioms GLCAmitsurTriple.last_tmul
#print axioms GLCAmitsurTriple.swap_first
#print axioms GLCAmitsurTriple.swap_middle
#print axioms GLCAmitsurTriple.swap_last
#print axioms GLCAmitsurTriple.inner_first
#print axioms GLCAmitsurTriple.inner_middle
#print axioms GLCAmitsurTriple.inner_last
#print axioms GLCAmitsurTriple.braid_apply
#print axioms GLCAmitsurTriple.braid
#print axioms GLCAmitsurOverlap.rightScalar
#print axioms GLCAmitsurOverlap.rightScalar_tmul
#print axioms GLCAmitsurOverlap.rightScalar_one
#print axioms GLCAmitsurOverlap.rightScalar_mul
#print axioms GLCAmitsurOverlap.rightScalar_comm
#print axioms GLCAmitsurOverlap.absorb
#print axioms GLCAmitsurOverlap.absorb_tmul
#print axioms GLCAmitsurOverlap.absorb_rightScalar
#print axioms GLCAmitsurOverlap.absorb_unit
#print axioms GLCAmitsurOverlap.transition
#print axioms GLCAmitsurOverlap.transition_tmul
#print axioms GLCAmitsurOverlap.transition_unit
#print axioms GLCAmitsurOverlap.transition_left
#print axioms GLCAmitsurOverlap.transition_right
#print axioms GLCAmitsurOverlap.transition_rho
#print axioms GLCAmitsurOverlap.transition_involutive
#print axioms GLCAmitsurOverlap.overlapEquiv
#print axioms GLCAmitsurOverlap.overlapEquiv_apply
#print axioms GLCAmitsurOverlap.overlapEquiv_symm_apply
#print axioms GLCAmitsurRoundTrip.baseInclusion
#print axioms GLCAmitsurRoundTrip.baseEquiv
#print axioms GLCAmitsurRoundTrip.baseEquiv_val
#print axioms GLCAmitsurRoundTrip.roundTrip
#print axioms GLCAmitsurRoundTrip.Preserves
#print axioms GLCAmitsurRoundTrip.preserves_id
#print axioms GLCAmitsurRoundTrip.preserves_comp
#print axioms GLCAmitsurRoundTrip.mapInvariants
#print axioms GLCAmitsurRoundTrip.mapInvariants_val
#print axioms GLCAmitsurRoundTrip.mapInvariants_id
#print axioms GLCAmitsurRoundTrip.mapInvariants_comp
#print axioms GLCAmitsurRoundTrip.recover_natural
#print axioms GLCAmitsurRoundTrip.canonical_preserves
#print axioms GLCAmitsurRoundTrip.baseEquiv_natural
#print axioms GLCAmitsurEffective.canonical
#print axioms GLCAmitsurEffective.canonical_tmul
#print axioms GLCAmitsurEffective.equalizerBaseChange
#print axioms GLCAmitsurEffective.recover
#print axioms GLCAmitsurEffective.recover_tmul
#print axioms GLCAmitsurEffective.recover_compatible
#print axioms GLCAmitsurCoaction.counit
#print axioms GLCAmitsurCoaction.counit_tmul
#print axioms GLCAmitsurCoaction.Datum
#print axioms GLCAmitsurCoaction.Datum.rho
#print axioms GLCAmitsurCoaction.Datum.counit_rho
#print axioms GLCAmitsurCoaction.Datum.coassoc
#print axioms GLCAmitsurCoaction.splitEqualizer
#print axioms GLCAmitsurCoaction.invariants
#print axioms GLCAmitsurCoaction.contract_rho
#print axioms GLCAmitsurCoaction.contract_unit
#print axioms GLCAmitsurCoaction.rho_counit
#print axioms GLCAmitsurCoaction.splitEquiv
#print axioms GLCAmitsurCoaction.splitEquiv_apply
#print axioms GLCAmitsurCoaction.splitEquiv_symm_apply
#print axioms GLCAmitsurIso.extend
#print axioms GLCAmitsurIso.extend_toLinearMap
#print axioms GLCAmitsurIso.extend_tmul
#print axioms GLCAmitsurIso.extend_symm
#print axioms GLCAmitsurIso.compatible_extend
#print axioms GLCAmitsurIso.bijective_extend_iff
#print axioms GLCAmitsurIso.descend
#print axioms GLCAmitsurIso.extend_descend
#print axioms GLCAmitsurIso.extend_injective
#print axioms GLCAmitsurIso.compatible_iff_existsUnique
#print axioms GLCAmitsurIso.compatible_symm
#print axioms GLCAmitsurIso.descend_symm
#print axioms GLCAmitsurHom.extend
#print axioms GLCAmitsurHom.extend_tmul
#print axioms GLCAmitsurHom.extend_unit
#print axioms GLCAmitsurHom.Compatible
#print axioms GLCAmitsurHom.compatible_extend
#print axioms GLCAmitsurHom.descend
#print axioms GLCAmitsurHom.unit_descend
#print axioms GLCAmitsurHom.extend_descend
#print axioms GLCAmitsurHom.extend_injective
#print axioms GLCAmitsurHom.compatible_iff_existsUnique
#print axioms GLCAmitsurHom.faceZero_commutes
#print axioms GLCAmitsurHom.compatible_iff_faceOne
#print axioms GLCAmitsurHom.comparison
#print axioms GLCAmitsurModule.unit
#print axioms GLCAmitsurModule.faceZero
#print axioms GLCAmitsurModule.faceOne
#print axioms GLCAmitsurModule.delta
#print axioms GLCAmitsurModule.unit_apply
#print axioms GLCAmitsurModule.faceZero_apply
#print axioms GLCAmitsurModule.faceOne_tmul
#print axioms GLCAmitsurModule.delta_tmul
#print axioms GLCAmitsurModule.contract
#print axioms GLCAmitsurModule.contract_tmul
#print axioms GLCAmitsurModule.contract_unit
#print axioms GLCAmitsurModule.contract_delta
#print axioms GLCAmitsurModule.tensor_exact
#print axioms GLCAmitsurModule.exact
#print axioms GLCAmitsurModule.unit_injective
#print axioms GLCAmitsurModule.equalizer
#print axioms GLCAmitsur.delta
#print axioms GLCAmitsur.delta_apply
#print axioms GLCAmitsur.delta_algebraMap
#print axioms GLCAmitsur.contract
#print axioms GLCAmitsur.contract_tmul
#print axioms GLCAmitsur.contract_delta
#print axioms GLCAmitsur.tensor_exact
#print axioms GLCAmitsur.scalar_exact
#print axioms GLCAmitsur.scalar_injective
#print axioms GLCAmitsur.equalizer
#print axioms GLCAffineLineStalk.Stalk
#print axioms GLCAffineLineStalk.stalkFraction
#print axioms GLCAffineLineStalk.mapStalk
#print axioms GLCAffineLineStalk.mapStalk_toStalk
#print axioms GLCAffineLineStalk.mapStalk_fraction
#print axioms GLCAffineLineStalk.mapStalk_id
#print axioms GLCAffineLineStalk.mapStalk_comp
#print axioms GLCAffineLineStalk.frameStalkEquiv
#print axioms GLCAffineLineStalk.frameStalkEquiv_toStalk
#print axioms GLCAffineLineStalk.frameStalkEquiv_fraction
#print axioms GLCAffineLineStalk.frameStalkEquiv_naturality
#print axioms GLCAffineLineStalk.frameStalkEquiv_symm_one
#print axioms GLCAffineOperator.extendDerivation
#print axioms GLCAffineOperator.extendDerivation_algebraMap
#print axioms GLCAffineOperator.localizationDerivation_ext
#print axioms GLCAffineOperator.extendDerivation_unique
#print axioms GLCAffineOperator.AwayX
#print axioms GLCAffineOperator.derivAwayX
#print axioms GLCAffineOperator.derivAwayX_apply_polynomial
#print axioms GLCAffineOperator.derivAwayX_apply_X
#print axioms GLCAffineOperator.derivAwayX_apply_invX
#print axioms GLCAffineOperator.derivation_mul_commutator
#print axioms GLCAffineOperator.derivAwayX_commutator
#print axioms GLCAffineOperator.polynomial_commutator
#print axioms GLC1.Torus.tangentEquiv
#print axioms GLC1.Torus.tangentEquiv_add
#print axioms GLC1.Torus.tangentEquiv_neg
#print axioms GLC1.Torus.adjoint
#print axioms GLC1.Torus.adjoint_eq
#print axioms GLC1.Torus.IsInvariant
#print axioms GLC1.Torus.isInvariant_all
#print axioms GLC1.Torus.chevalley_eq_zero_iff
#print axioms GLC1.Torus.chevalley_changeBasis_iff
#print axioms GLC1.Torus.baseChangeCovector
#print axioms GLC1.Torus.baseChangeCovector_single
#print axioms GLC1.Torus.baseChangeCovector_id
#print axioms GLC1.Torus.baseChangeCovector_comp
#print axioms GLC1.Torus.baseChangeCovector_apply
#print axioms GLC1.Torus.baseChangeCovector_aeval
#print axioms GLC1.Torus.chevalley_baseChange
#print axioms GLC1.Torus.chevalley_baseChange_iff
#print axioms GLC1.Torus.restrictions_zero_iff
#print axioms GLC1.Torus.InChevalleyZeroFiber
#print axioms GLC1.Torus.chevalley_on_cover_iff
#print axioms GLC1.Torus.chevalley_on_cover_iff_all
#print axioms GLC1.Torus.TorusAction
#print axioms GLC1.Torus.TorusAction.transition
#print axioms GLC1.Torus.TorusAction.act_transition
#print axioms GLC1.Torus.TorusAction.transition_mul
#print axioms GLC1.Torus.TorusAction.transition_res
#print axioms GLC1.Torus.coadjoint
#print axioms GLC1.Torus.coadjoint_eq
#print axioms GLC1.Torus.TorusAction.coadjoint_transition
#print axioms GLC1.Torus.coordinatePresheaf
#print axioms GLC1.Torus.coordinateSheaf
#print axioms GLC1.Torus.coadjointFrame
#print axioms GLC1.Torus.restrictCovector
#print axioms GLC1.Torus.coadjointFrame_restrict
#print axioms GLC1.Torus.TorusAction.Matches
#print axioms GLC1.Torus.TorusAction.matches_iff
#print axioms GLC1.Torus.TorusAction.matches_iff_existsUnique
#print axioms GLC1.Torus.FramedCover
#print axioms GLC1.Torus.FramedCover.chart
#print axioms GLC1.Torus.FramedCover.toCharts
#print axioms GLC1.Torus.FramedCover.toCharts_injective
#print axioms GLC1.Torus.FramedCover.matches_iff_mem_range
#print axioms GLC1.Torus.FramedCover.matching
#print axioms GLC1.Torus.FramedCover.sectionEquiv
#print axioms GLC1.Torus.FramedCover.sectionEquiv_apply
#print axioms GLC1.Torus.FramedCover.changeCover
#print axioms GLC1.Torus.FramedCover.changeCover_sectionEquiv
#print axioms GLC1.Torus.FramedCover.glue_changeCover
#print axioms GLC1.Torus.FramedCover.changeCover_self
#print axioms GLC1.Torus.FramedCover.changeCover_trans
#print axioms GLC1.Torus.FramedCover.changeCover_refine
#print axioms GLC1.Torus.FramedCover.reframe
#print axioms GLC1.Torus.FramedCover.changeCover_reframe
#print axioms GLC1.Torus.FramedCover.ChartLift
#print axioms GLC1.Torus.FramedCover.ChartLift.identity
#print axioms GLC1.Torus.FramedCover.ChartLift.comp
#print axioms GLC1.Torus.FramedCover.ChartLift.local_eq
#print axioms GLC1.Torus.FramedCover.ChartLift.family
#print axioms GLC1.Torus.FramedCover.ChartLift.family_eq
#print axioms GLC1.Torus.FramedCover.ChartLift.restrict
#print axioms GLC1.Torus.FramedCover.ChartLift.restrict_apply
#print axioms GLC1.Torus.FramedCover.ChartLift.glue_restrict
#print axioms GLC1.Torus.FramedCover.ChartLift.restrict_independent
#print axioms GLC1.Torus.FramedCover.ChartLift.restrict_over_id
#print axioms GLC1.Torus.FramedCover.ChartLift.restrict_identity
#print axioms GLC1.Torus.FramedCover.ChartLift.restrict_comp
#print axioms GLC1.Torus.AffineLine.connection
#print axioms GLC1.Torus.AffineLine.connection_apply
#print axioms GLC1.Torus.AffineLine.connection_leibniz
#print axioms GLC1.Torus.AffineLine.contract_connection
#print axioms GLC1.Torus.AffineLine.contract_connection_away
#print axioms GLC1.Torus.AffineLine.connection_constant
#print axioms GLC1.Torus.AffineLine.horizontal_iff_derivative
#print axioms GLC1.Torus.AffineLine.horizontal_iff_constant
#print axioms GLC1.Torus.AffineLine.horizontalEval
#print axioms GLC1.Torus.AffineLine.eval_zero_iff
#print axioms GLC1.Torus.AffineLine.chevalley_at_iff
#print axioms GLC1.Torus.PuncturedLine.polynomial_injective
#print axioms GLC1.Torus.PuncturedLine.numerator_eq
#print axioms GLC1.Torus.PuncturedLine.evalAt
#print axioms GLC1.Torus.PuncturedLine.evalAt_polynomial
#print axioms GLC1.Torus.PuncturedLine.evalAt_invX
#print axioms GLC1.Torus.PuncturedLine.coordinateDerivative
#print axioms GLC1.Torus.PuncturedLine.eq_monomial
#print axioms GLC1.Torus.PuncturedLine.deriv_eq_zero_iff
#print axioms GLC1.Torus.PuncturedLine.horizontal_iff_constant
#print axioms GLC1.Torus.PuncturedLine.horizontalEval
#print axioms GLC1.Torus.PuncturedLine.eval_zero_iff
#print axioms GLC1.Torus.PuncturedLine.chevalley_at_iff
#print axioms GLC1.Torus.PuncturedLine.derivation_ext
#print axioms GLC1.Torus.PuncturedLine.kaehlerEquiv
#print axioms GLC1.Torus.PuncturedLine.kaehlerEquiv_D
#print axioms GLC1.Torus.PuncturedLine.kaehlerEquiv_symm
#print axioms GLC1.Torus.PuncturedLine.existsUnique_smul_dX
#print axioms GLC1.Torus.PuncturedLine.span_dX
#print axioms GLC1.Torus.PuncturedLine.D_eq_smul_dX
#print axioms GLC1.Torus.PuncturedLine.D_eq_zero_iff
#print axioms GLC1.Torus.PuncturedLine.D_invX
#print axioms GLC1.Torus.PuncturedLine.connection
#print axioms GLC1.Torus.PuncturedLine.connection_zero_iff
#print axioms GLC1.Torus.PuncturedLine.D_zero_iff_constant
#print axioms GLC1.Torus.PuncturedLine.chevalley_of_connection_eq_zero
#print axioms GLC1.Torus.PuncturedLine.logConnection
#print axioms GLC1.Torus.PuncturedLine.logConnection_apply
#print axioms GLC1.Torus.PuncturedLine.logConnection_leibniz
#print axioms GLC1.Torus.PuncturedLine.D_X_mul
#print axioms GLC1.Torus.PuncturedLine.logConnection_zero_iff
#print axioms GLC1.Torus.PuncturedLine.logConnection_invX
#print axioms GLC1.Torus.PuncturedLine.logConnection_constant_iff
#print axioms GLC1.Torus.PuncturedLine.logHorizontal_iff
#print axioms GLC1.Torus.PuncturedLine.ker_logConnection
#print axioms GLC1.Torus.PuncturedLine.logHorizontalEval
#print axioms GLC1.Torus.PuncturedLine.logHorizontalEval_apply
#print axioms GLC1.Torus.PuncturedLine.logHorizontalEval_symm
#print axioms GLC1.Torus.PuncturedLine.residueConnection
#print axioms GLC1.Torus.PuncturedLine.residueConnection_apply
#print axioms GLC1.Torus.PuncturedLine.residueConnection_leibniz
#print axioms GLC1.Torus.PuncturedLine.residueConnection_one
#print axioms GLC1.Torus.PuncturedLine.residue_zero_iff_euler
#print axioms GLC1.Torus.PuncturedLine.residue_zero_iff_numerator
#print axioms GLC1.Torus.PuncturedLine.residue_zero_iff_coeff
#print axioms GLC1.Torus.PuncturedLine.ker_residue_of_nonintegral
#print axioms GLC1.Torus.PuncturedLine.residue_monomial_iff
#print axioms GLC1.Torus.PuncturedLine.ker_residue_eq_bot_iff
#print axioms GLC1.Torus.PuncturedLine.ker_residue_half
#print axioms GLC1.Torus.PuncturedLine.logCoeff
#print axioms GLC1.Torus.PuncturedLine.half_monomial
#print axioms GLC1.Torus.PuncturedLine.halfPrimitive
#print axioms GLC1.Torus.PuncturedLine.halfPrimitive_spec
#print axioms GLC1.Torus.PuncturedLine.half_bijective
#print axioms GLC1.Torus.PuncturedLine.residue_logCoeff_monomial
#print axioms GLC1.Torus.PuncturedLine.residuePrimitive
#print axioms GLC1.Torus.PuncturedLine.residuePrimitive_spec
#print axioms GLC1.Torus.PuncturedLine.residue_bijective_of_nonintegral
#print axioms GLC1.Torus.PuncturedLine.residue_bijective_iff
#print axioms GLC1.coarse
#print axioms GLC1.coarseAdjunction
#print axioms GLC1.whittakerNormalization
#print axioms GLC1.UnitalAction.orbitFamily
#print axioms GLC1.UnitalAction.orbitUnit_naturality
#print axioms GLC1.UnitalAction.coarseNormalization
#print axioms GLC1.UnitalAction.ofMonoidal
#print axioms GLC1.orbitTensorIso_naturality
#print axioms GLC1.orbitTensorIso_spectral_naturality
#print axioms GLC1.orbitTensorIso_associativity
#print axioms GLC1.orbitTensorIso_left_unit
#print axioms GLC1.orbitTensorIso_right_unit
#print axioms GLC1.leftOrbit
#print axioms GLC1.leftOrbitUnit
#print axioms GLC1.leftOrbitTensorIso
#print axioms GLC1.leftOrbitTensorIso_spectral_naturality
#print axioms GLC1.leftOrbitTensorIso_associativity
#print axioms GLC1.leftOrbitTensorIso_left_unit
#print axioms GLC1.leftOrbitTensorIso_right_unit
#print axioms GLC1.leftCoarseNormalization
#print axioms GLCEndpoint.counit_isIso_of_unit
#print axioms GLCEndpoint.equivalenceOfUnit
#print axioms GLCEndpoint.spectralEquivalence
#print axioms GLC1.CompactLift.boundedLift
#print axioms GLC1.CompactLift.lift
#print axioms GLC1.CompactLift.comparison
#print axioms GLC1.CompactLift.boundedLiftIso
#print axioms GLCUnit.unit_isIso
#print axioms GLCUnit.spectralEquivalence
#print axioms GLCDetection.localizationTriangle
#print axioms GLCDetection.triangleMap
#print axioms GLCDetection.isIso_iff
#print axioms GLCDetection.isIso_iff_on_open
#print axioms GLC1.CompactExtension.restriction
#print axioms GLC1.CompactExtension.Extension
#print axioms GLC1.CompactExtension.chooseExtension
#print axioms GLC1.CompactExtension.restrictedComparison
#print axioms GLC1.CompactExtension.comparison
#print axioms GLC1.CompactExtension.comparison_restrict
#print axioms GLC1.CompactExtension.comparison_unique
#print axioms GLC1.CompactExtension.assemble
#print axioms GLCFoundations.linearHomComplex
#print axioms GLCFoundations.forget_linearHomComplex
#print axioms GLCFoundations.precompose
#print axioms GLCFoundations.postcompose
#print axioms GLCFoundations.precompose_id
#print axioms GLCFoundations.postcompose_id
#print axioms GLCFoundations.precompose_comp
#print axioms GLCFoundations.postcompose_comp
#print axioms GLCFoundations.precompose_postcompose
#print axioms GLCFoundations.mappingInTarget
#print axioms GLCFoundations.mappingBifunctor
#print axioms GLCFoundations.singleAt
#print axioms GLCFoundations.offDegree_eq_zero
#print axioms GLCFoundations.witness
#print axioms GLCFoundations.witness_not_zero
#print axioms GLCFoundations.witness_cycle_not_boundary
#print axioms GLCFoundations.unitComplex
#print axioms GLCFoundations.evalUnit
#print axioms GLCFoundations.evalUnit_bijective
#print axioms GLCFoundations.evalUnitIso
#print axioms GLCFoundations.mappingUnitNatIso
#print axioms GLCFoundations.quasiIso_mappingUnit_iff
#print axioms GLCFoundations.mappingUnit_inverts
#print axioms GLCFoundations.derivedMappingUnit
#print axioms GLCFoundations.derivedMappingUnit_fac
#print axioms GLCFoundations.derivedMappingUnitIso
#print axioms GLCFoundations.derivedMappingUnitIso_app
#print axioms GLCFoundations.mappingUnitHomologyNatIso
#print axioms GLCFoundations.mappingUnitLocalizedHomologyNatIso
#print axioms GLCFoundations.fieldMapping
#print axioms GLCFoundations.fieldMappingHomologyIso
#print axioms GLCFoundations.localizedFieldMappingHomologyIso
#print axioms GLCFoundations.fieldMapping_isZero_homology
#print axioms GLCFoundations.fieldMappingClass
#print axioms GLCFoundations.fieldMappingClass_ne_zero
#print axioms GLCFoundations.goodTruncationHomologyIso
#print axioms GLCFoundations.mappingChains
#print axioms GLCFoundations.simplicialMapping
#print axioms GLCFoundations.simplicialMappingNormalization
#print axioms GLCFoundations.simplicialMappingHomologyIso
#print axioms GLCFoundations.boundedFieldComplex
#print axioms GLCFoundations.boundedFieldSimplicialMapping
#print axioms GLCFoundations.boundedFieldSimplicialMappingNormalization
#print axioms GLCFoundations.boundedFieldSingle
#print axioms GLCFoundations.normalizedFieldMapping
#print axioms GLCFoundations.normalizedFieldMapping_isZero_H0
#print axioms GLCFoundations.normalizedFieldMappingH1Iso
#print axioms GLCFoundations.normalizedFieldMappingClass
#print axioms GLCFoundations.normalizedFieldMappingClass_ne_zero
#print axioms GLCFoundations.identityDisk
#print axioms GLCFoundations.identityDisk_goodTruncation_isZero
#print axioms GLCFoundations.identityDisk_brutalXZeroIso
#print axioms GLCFoundations.identityDisk_brutalXZero_not_isZero
#print axioms GLCFoundations.Moore.vertexClass
#print axioms GLCFoundations.Moore.vertexClass_surjective
#print axioms GLCFoundations.Moore.vertexClass_eq_iff
#print axioms GLCFoundations.Moore.vertexIso
#print axioms GLCFoundations.Moore.vertexIso_naturality
#print axioms GLCFoundations.Moore.vertexClass_naturality
#print axioms GLCFoundations.Moore.vertexClass_eq_iff_d
#print axioms GLCFoundations.mappingModule
#print axioms GLCFoundations.vertexHomEquiv
#print axioms GLCFoundations.vertexHomEquiv_naturality
#print axioms GLCFoundations.vertexHomEquiv_of_chainMap
#print axioms GLCFoundations.vertexClass_eq_iff_homotopy
#print axioms GLCFoundations.normalizedHomotopyEquiv
#print axioms GLCFoundations.normalizedHomotopyEquiv_vertex
#print axioms GLCFoundations.normalizedHomotopyEquiv_naturality
#print axioms GLCFoundations.normalizedHom
#print axioms GLCFoundations.mappingClass
#print axioms GLCFoundations.mappingClass_vertex
#print axioms GLCFoundations.normalizedHomotopyEquiv_mappingClass
#print axioms GLCFoundations.normalizedId
#print axioms GLCFoundations.normalizedComp
#print axioms GLCFoundations.normalizedHomotopyEquiv_id
#print axioms GLCFoundations.normalizedHomotopyEquiv_comp
#print axioms GLCFoundations.normalizedComp_mappingClass
#print axioms GLCFoundations.normalizedComp_vertex
#print axioms GLCFoundations.mappingClass_comp_congr
#print axioms GLCFoundations.normalizedId_comp
#print axioms GLCFoundations.normalizedComp_id
#print axioms GLCFoundations.normalizedComp_assoc
#print axioms GLCFoundations.normalizedComp_action
#print axioms GLCFoundations.MappingHZero
#print axioms GLCFoundations.MappingHZero.category
#print axioms GLCFoundations.MappingHZero.preadditive
#print axioms GLCFoundations.MappingHZero.linear
#print axioms GLCFoundations.MappingHZero.comparison
#print axioms GLCFoundations.MappingHZero.comparison_additive
#print axioms GLCFoundations.MappingHZero.comparison_linear
#print axioms GLCFoundations.MappingHZero.comparison_full
#print axioms GLCFoundations.MappingHZero.comparison_faithful
#print axioms GLCFoundations.MappingHZero.comparison_essSurj
#print axioms GLCFoundations.MappingHZero.comparison_isEquivalence
#print axioms GLCFoundations.MappingHZero.equivalence
#print axioms GLCFoundations.Moore.basedEdges
#print axioms GLCFoundations.Moore.edgeClass
#print axioms GLCFoundations.Moore.edgeClass_surjective
#print axioms GLCFoundations.Moore.edgeClass_eq_iff
#print axioms GLCFoundations.Moore.vertexClass_eq_iff_edge
#print axioms GLCFoundations.Moore.edgeClass_eq_iff_triangle
#print axioms GLCFoundations.Moore.mapBasedEdge
#print axioms GLCFoundations.Moore.edgeClass_naturality
#print axioms GLCFoundations.goodTruncationHomologyIso_naturality
#print axioms GLCFoundations.linearHomTargetShiftIso_naturality_target
#print axioms GLCFoundations.simplicialMappingHomologyIso_naturality
#print axioms GLCFoundations.normalizedShiftIso
#print axioms GLCFoundations.normalizedShiftIso_naturality
#print axioms GLCFoundations.normalizedShiftedHomEquiv
#print axioms GLCFoundations.normalizedShiftedHomEquiv_naturality
#print axioms GLCFoundations.basedEdgeShiftedHom
#print axioms GLCFoundations.basedEdgeShiftedHom_surjective
#print axioms GLCFoundations.basedEdgeShiftedHom_eq_iff
#print axioms GLCFoundations.basedEdgeShiftedHom_naturality
#print axioms GLCFoundations.homotopyShiftClass
#print axioms GLCFoundations.homotopyShiftClass_map
#print axioms GLCFoundations.homotopyShiftClassLinear
#print axioms GLCFoundations.mappingHomology
#print axioms GLCFoundations.normalizedPre
#print axioms GLCFoundations.normalizedPost
#print axioms GLCFoundations.normalizedShiftedHomEquiv_pre
#print axioms GLCFoundations.normalizedShiftedHomEquiv_post
#print axioms GLCFoundations.normalizedPre_id
#print axioms GLCFoundations.normalizedPost_id
#print axioms GLCFoundations.normalizedPre_comp
#print axioms GLCFoundations.normalizedPost_comp
#print axioms GLCFoundations.normalizedPre_post
#print axioms GLCFoundations.normalizedActions_map
#print axioms GLCFoundations.mappingClass_homotopy
#print axioms GLCFoundations.normalizedActionMap
#print axioms GLCFoundations.normalizedActions_homotopy
#print axioms GLCFoundations.normalizedActions_null_source
#print axioms GLCFoundations.normalizedActions_null_target
#print axioms GLCFoundations.normalizedActionsLinear
#print axioms GLCFoundations.normalizedActions
#print axioms GLCFoundations.normalizedActions_apply
#print axioms GLCFoundations.normalizedActions_mappingClass
#print axioms GLCFoundations.normalizedActions_id
#print axioms GLCFoundations.normalizedActions_comp
#print axioms GLCFoundations.normalizedHomologyBifunctor
#print axioms GLCFoundations.mappingClass_surjective
#print axioms GLCFoundations.normalizedActions_zero
#print axioms GLCFoundations.normalizedActions_edgeClass
#print axioms GLCFoundations.normalizedActions_edge_null
#print axioms GLCFoundations.gradedHomEquiv
#print axioms GLCFoundations.gradedHomEquiv_succ
#print axioms GLCFoundations.gradedHomEquiv_mappingClass
#print axioms GLCFoundations.normalizedProductOfEq
#print axioms GLCFoundations.normalizedProduct
#print axioms GLCFoundations.gradedHomEquiv_product_map
#print axioms GLCFoundations.normalizedProduct_ne_zero_iff
#print axioms GLCFoundations.exists_basedEdges_product_ne_zero
#print axioms GLCFoundations.normalizedProduct_assoc
#print axioms GLCFoundations.normalizedProduct_zero_zero
#print axioms GLCFoundations.normalizedProduct_zero_right
#print axioms GLCFoundations.normalizedProduct_zero_left
#print axioms GLCFoundations.normalizedProduct_id
#print axioms GLCFoundations.normalizedId_product
#print axioms GLCFoundations.fieldMappingSimplices
#print axioms GLCFoundations.fieldMapping_vertex_boundary
#print axioms GLCFoundations.fieldMappingEdgeScalar
#print axioms GLCFoundations.fieldMappingEdgeScalar_surjective
#print axioms GLCFoundations.fieldMappingEdgeScalar_eq_iff
#print axioms GLCFoundations.fieldMapping_exists_nonboundary_edge
#print axioms GLCFoundations.diskMappingSimplices
#print axioms GLCFoundations.diskMapping_normalization_isZero
#print axioms GLCFoundations.evalFreeMap
#print axioms GLCFoundations.evalFreeMap_closed
#print axioms GLCFoundations.freeMapCycleEquiv
#print axioms GLCFoundations.freeMap_homotopy_iff
#print axioms GLCFoundations.freeMapShort
#print axioms GLCFoundations.freeMapClass
#print axioms GLCFoundations.freeMapClass_surjective
#print axioms GLCFoundations.freeMapClass_eq_iff
#print axioms GLCFoundations.freeMapHomologyIso
#print axioms GLCFoundations.freeHomotopyEquiv
#print axioms GLCFoundations.freeHomotopyEquiv_map
#print axioms GLCFoundations.freeHomotopyLinearEquiv
#print axioms GLCFoundations.freeH0Generator
#print axioms GLCFoundations.freeHomotopyEquiv_homologyMap
#print axioms GLCFoundations.evalFreeDerived
#print axioms GLCFoundations.evalFreeDerived_map
#print axioms GLCFoundations.freeDerived_map_surjective
#print axioms GLCFoundations.freeDerivedHomEquiv
#print axioms GLCFoundations.evalFreeDerived_comp
#print axioms GLCFoundations.freeDerivedHomAddEquiv
#print axioms GLCFoundations.freeDerivedHomMappingAddEquiv
#print axioms GLCFoundations.freeShiftedDerivedHomAddEquiv
#print axioms GLCFoundations.freeShiftedDerivedHomAddEquiv_comp_map
#print axioms GLCFoundations.freeShiftedDerivedHomMappingAddEquiv
#print axioms GLCFoundations.freeShiftedDerivedHomMappingAddEquiv_comp_map
#print axioms GLCFoundations.negativeFieldDerivedMap
#print axioms GLCFoundations.negativeFieldDerivedMap_ne_zero
#print axioms GLCFoundations.negativeFieldDerivedMap_other_degree
#print axioms GLCFoundations.freeShiftedHom
#print axioms GLCFoundations.freeShiftedPost
#print axioms GLCFoundations.freeShiftedPost_comp
#print axioms GLCFoundations.freeShiftedPost_bijective_of_isIso
#print axioms GLCFoundations.isIso_iff_freeShiftedPost_bijective
#print axioms GLCFoundations.isZero_iff_freeShiftedHom_subsingleton
#print axioms GLCFoundations.exactColimitHomologyIso
#print axioms GLCFoundations.exactColimitHomologyIso_ι
#print axioms GLCFoundations.colimitHomologyIso
#print axioms GLCFoundations.colimitHomologyIso_ι
#print axioms GLCFoundations.colimitHomologyIso_naturality
#print axioms GLCFoundations.quasiIso_exactColimMap
#print axioms GLCFoundations.moduleCoproductHomologyIso
#print axioms GLCFoundations.moduleFilteredHomologyIso
#print axioms GLCFoundations.derivedMap_eq_zero_lift
#print axioms GLCFoundations.localizedCoproduct_hom_ext
#print axioms GLCFoundations.localizedCoproduct_exists_desc
#print axioms GLCFoundations.localizedCoproductIsColimit
#print axioms GLCFoundations.derivedQ_preservesCoproducts
#print axioms GLCFoundations.derived_hasCoproducts
#print axioms GLCFoundations.derivedHomology_preservesCoproducts
#print axioms GLCFoundations.freeDerivedCoyoneda
#print axioms GLCFoundations.freeDerivedCoyonedaIso
#print axioms GLCFoundations.freeDerivedCoyoneda_preservesCoproducts
#print axioms GLCFoundations.zeroDifferentialComplex
#print axioms GLCFoundations.zeroDifferentialHomologyIso
#print axioms GLCFoundations.fieldCohomologySection
#print axioms GLCFoundations.fieldCohomologySection_π
#print axioms GLCFoundations.fieldCohomologyModelMap
#print axioms GLCFoundations.fieldCohomologyModelMap_homologyMap
#print axioms GLCFoundations.fieldCohomologyModelMap_quasiIso
#print axioms GLCFoundations.fieldCyclesRetraction
#print axioms GLCFoundations.fieldCyclesRetraction_comp
#print axioms GLCFoundations.fieldCohomologyModelProjection
#print axioms GLCFoundations.fieldCohomologyModelMap_projection
#print axioms GLCFoundations.fieldCohomologyModelHomotopy
#print axioms GLCFoundations.fieldCohomologyModelHomotopyEquiv
#print axioms GLCFoundations.fieldAcyclicContraction
#print axioms GLCFoundations.fieldDerivedCohomologyModelIso
#print axioms GLCFoundations.BoundedFiniteFieldGrading
#print axioms GLCFoundations.boundedFiniteFieldGrading_congr
#print axioms GLCFoundations.boundedFiniteFieldCohomology
#print axioms GLCFoundations.fieldRankComplex
#print axioms GLCFoundations.fieldFinrank_bounded
#print axioms GLCFoundations.fieldRankComplex_bounded
#print axioms GLCFoundations.fieldRankComplexIso
#print axioms GLCFoundations.FieldPerfect
#print axioms GLCFoundations.fieldPerfect_iff_boundedCohomology
#print axioms GLCFoundations.fieldPerfect_iff_rankComplex
#print axioms GLCFoundations.fieldRankComplex_cohomology_finrank
#print axioms GLCFoundations.fieldRankComplex_iso_iff
#print axioms GLCFoundations.fieldRankComplex_perfect_iff
#print axioms GLCFoundations.fieldTerm
#print axioms GLCFoundations.fieldBasisLeg
#print axioms GLCFoundations.fieldBasisCofan
#print axioms GLCFoundations.fieldBasisCofanIsColimit
#print axioms GLCFoundations.fieldRankBasis_finite
#print axioms GLCFoundations.fieldBasisCofanDerivedIsColimit
#print axioms GLCFoundations.fieldDerivedBasisPresentation
#print axioms GLCFoundations.fieldDerived_hasBasisPresentation
#print axioms GLCFoundations.fieldPerfect_hasFiniteBasisPresentation
#print axioms GLCFoundations.addGroupDirectSumCofan
#print axioms GLCFoundations.addGroupDirectSumCofanIsColimit
#print axioms GLCFoundations.CoproductFiniteSupport
#print axioms GLCFoundations.coproductHomComparison
#print axioms GLCFoundations.coproductHomComparison_of
#print axioms GLCFoundations.coproductHomComparison_coordinate
#print axioms GLCFoundations.coproductHomComparison_injective
#print axioms GLCFoundations.coproductHomComparison_surjective_iff
#print axioms GLCFoundations.coproductHom_isColimit_iff_finiteSupport
#print axioms GLCFoundations.coproductCompact_iff_finiteSupport
#print axioms GLCFoundations.coproductFiniteSupport_of_retract
#print axioms GLCFoundations.coproductFiniteSupport_of_finiteCofan
#print axioms GLCFoundations.coproductFiniteSupport_factors_through_finite
#print axioms GLCFoundations.coproductFiniteSupport_retract_finite
#print axioms GLCFoundations.fieldTermDerivedShiftIso
#print axioms GLCFoundations.fieldTermDerived_preservesCoproducts
#print axioms GLCFoundations.fieldFiniteCofan_perfect
#print axioms GLCFoundations.fieldPerfect_of_retract
#print axioms GLCFoundations.fieldPerfect_finiteSupport
#print axioms GLCFoundations.fieldPerfect_of_finiteSupport
#print axioms GLCFoundations.fieldPerfect_iff_coproductCompact
#print axioms GLCFoundations.DgModel
#print axioms GLCFoundations.DgModel.StrictFunctor
#print axioms GLCFoundations.DgModel.restrict
#print axioms GLCFoundations.DgModel.restrictInclusion
#print axioms GLCFoundations.DgModel.restrictInclusion_map_isIso
#print axioms GLCFoundations.dgCochainComp
#print axioms GLCFoundations.cochainDgModel
#print axioms GLCFoundations.dgCochainComp_ofHom
#print axioms GLCFoundations.splitFieldDgModel
#print axioms GLCFoundations.splitFieldDgInclusion
#print axioms GLCFoundations.splitFieldDgInclusion_map_isIso
#print axioms GLCFoundations.splitFieldDgHom_d_eq_zero
#print axioms GLCFoundations.splitFieldDgObjectHomotopyEquiv
#print axioms GLCFoundations.splitFieldDgObjectHomotopyIso
#print axioms GLCFoundations.DgModel.ConeInclusions
#print axioms GLCFoundations.DgModel.ConeInclusions.recover
#print axioms GLCFoundations.DgModel.ConeInclusions.eq_zero
#print axioms GLCFoundations.mappingConeInclusions
#print axioms GLCFoundations.splitField_noConeInclusions
#print axioms GLCFoundations.splitField_ground_id_ne_zero
#print axioms GLCFoundations.splitField_identity_cone_test
#print axioms GLCFoundations.linearHomConeCoords
#print axioms GLCFoundations.linearHomCone_differential
#print axioms GLCFoundations.linearHomTargetConeIso
#print axioms GLCFoundations.linearHomTargetConeIso_apply
#print axioms GLCFoundations.linearHomTargetConeIso_inv_apply
#print axioms GLCFoundations.linearHomTargetConeIso_naturality_source
#print axioms GLCFoundations.linearHomCone_signed_test
#print axioms GLCFoundations.coneMap_fst
#print axioms GLCFoundations.coneMap_snd
#print axioms GLCFoundations.linearHomConeCoords_map
#print axioms GLCFoundations.postcompose_square
#print axioms GLCFoundations.linearHomTargetConeIso_naturality_target
#print axioms GLCFoundations.linearHomTargetConeIso_map_apply
#print axioms GLCFoundations.cochainConeFunctor
#print axioms GLCFoundations.linearHomTargetConeNatIso
#print axioms GLCFoundations.linearHomConeSquare_signed_test
#print axioms GLCFoundations.moduleConeCoords
#print axioms GLCFoundations.moduleConeCoords_d
#print axioms GLCFoundations.linearHomSourceConeCoords
#print axioms GLCFoundations.linearHomSourceCone_differential
#print axioms GLCFoundations.linearHomSourceConeIso
#print axioms GLCFoundations.linearHomSourceConeIso_apply
#print axioms GLCFoundations.linearHomSourceConeCoords_map
#print axioms GLCFoundations.precompose_square
#print axioms GLCFoundations.linearHomSourceConeIso_naturality_source
#print axioms GLCFoundations.linearHomSourceCone_signed_test
#print axioms GLCFoundations.linearHomSourceConeCoords_postcompose
#print axioms GLCFoundations.linearHomSourceConeIso_naturality_target
#print axioms GLCFoundations.precomposeArrow
#print axioms GLCFoundations.linearHomSourceConeNatIso
#print axioms GLCFoundations.linearHomSourceConeTarget_signed_test
#print axioms GLCFoundations.precompose_mixed_square
#print axioms GLCFoundations.precomposeArrowProd
#print axioms GLCFoundations.linearHomSourceConeIso_naturality_mixed
#print axioms GLCFoundations.linearHomSourceConeProdNatIso
#print axioms GLCFoundations.linearHomSourceConeMixed_signed_test
#print axioms GLCFoundations.quasiIso_iff_mappingCone_acyclic
#print axioms GLCFoundations.linearHomSourceConeHomologyIso
#print axioms GLCFoundations.linearHomSourceCone_exactAt_iff
#print axioms GLCFoundations.precompose_quasiIso_iff_linearHomSourceCone_acyclic
#print axioms GLCFoundations.linearHomSourceCone_not_exactAt_of_precompose_zero
#print axioms GLCFoundations.linearHomIdClass
#print axioms GLCFoundations.linearHomIdClass_eq_zero_iff
#print axioms GLCFoundations.linearHom_acyclic_of_contraction
#print axioms GLCFoundations.precompose_cone_quasiIso_iff_idClass_eq_zero
#print axioms GLCFoundations.forall_precompose_quasiIso_iff_cone_contractible
#print axioms GLCFoundations.forall_precompose_quasiIso_iff_precompose_cone
#print axioms GLCFoundations.linearHomIdClass_eq_zero_iff_hZero
#print axioms GLCFoundations.homotopyEquivOfIsIsoQuotientMap
#print axioms GLCFoundations.isIso_quotient_map_iff_homotopyEquivalences
#print axioms GLCFoundations.biprod_inl_homotopyEquivalence_of_contraction
#print axioms GLCFoundations.cone_contractible_iff_isIso_quotient_map
#print axioms GLCFoundations.precompose_cone_quasiIso_iff_isIso_quotient_map
#print axioms GLCFoundations.homotopyEquivOfPrecomposeConeQuasiIso
#print axioms GLCFoundations.homotopyEquivOfPrecomposeConeQuasiIso_hom
#print axioms GLCFoundations.forall_precompose_quasiIso_iff_homotopyEquivalences
#print axioms GLCFoundations.linearHomSourceConeSuspIso
#print axioms GLCFoundations.linearHomSourceConeSuspIso_triangle
#print axioms GLCFoundations.linearHomHZeroEquiv
#print axioms GLCFoundations.linearHomHZeroEquiv_precompose
#print axioms GLCFoundations.sourceConeBoundary
#print axioms GLCFoundations.sourceConeHomotopy_exact
#print axioms GLCFoundations.linearHomHZeroEquiv_map
#print axioms GLCFoundations.sourceConeBoundary_naturality
#print axioms GLCFoundations.sourceConeBoundary_triangle
#print axioms GLCFoundations.sourceConeBoundary_triangleh
#print axioms GLCFoundations.sourceConeBoundary_naturality_source
#print axioms GLCFoundations.sourceConeBoundary_naturality_mixed
#print axioms GLCFoundations.DgModel.CyclesZero
#print axioms GLCFoundations.DgModel.BoundaryRel
#print axioms GLCFoundations.DgModel.boundarySetoid
#print axioms GLCFoundations.DgModel.cycleId
#print axioms GLCFoundations.DgModel.cycleComp
#print axioms GLCFoundations.DgModel.cycleComp_boundary
#print axioms GLCFoundations.DgModel.HZero
#print axioms GLCFoundations.DgModel.hZeroObj
#print axioms GLCFoundations.DgModel.hZeroCategory
#print axioms GLCFoundations.DgModel.hZeroClass
#print axioms GLCFoundations.DgModel.hZeroClass_eq_iff
#print axioms GLCFoundations.DgModel.hZeroClass_id
#print axioms GLCFoundations.DgModel.hZeroClass_comp
#print axioms GLCFoundations.DgModel.StrictFunctor.hZero
#print axioms GLCFoundations.DgModel.StrictFunctor.IsQuasiEquivalence
#print axioms GLCFoundations.cochainCycleOfHom
#print axioms GLCFoundations.cochainHomOfCycle
#print axioms GLCFoundations.ofHom_cochainHomOfCycle
#print axioms GLCFoundations.cochainHomOfCycle_ofHom
#print axioms GLCFoundations.cochainBoundaryRel_iff_homotopy
#print axioms GLCFoundations.cochainHZeroClass_eq_iff_homotopy
#print axioms GLCFoundations.cochainHZeroComparison
#print axioms GLCFoundations.cochainHZeroComparison_isEquivalence
#print axioms GLCFoundations.cochainHZeroEquivalence
#print axioms GLCFoundations.splitFieldDgInclusion_isQuasiEquivalence
#print axioms GLCFoundations.zeroDifferentialHomologyIso_naturality
#print axioms GLCFoundations.zeroDifferential_isIso_of_quasiIso
#print axioms GLCFoundations.fieldQuasiIso_homotopyCategory_isIso
#print axioms GLCFoundations.fieldQuasiIsoHomotopyEquiv
#print axioms GLCFoundations.fieldQuasiIsoHomotopyEquiv_hom
#print axioms GLCFoundations.postcomposeHomotopy
#print axioms GLCFoundations.precomposeHomotopy
#print axioms GLCFoundations.postcomposeHomotopyEquiv
#print axioms GLCFoundations.precomposeHomotopyEquiv
#print axioms GLCFoundations.postcompose_field_quasiIso
#print axioms GLCFoundations.precompose_field_quasiIso
#print axioms GLCFoundations.mapping_field_quasiIso
#print axioms GLCFoundations.linearHomTargetShiftIso
#print axioms GLCFoundations.linearHomSourceShiftIso
#print axioms GLCFoundations.linearHomTargetShiftIso_hom_apply
#print axioms GLCFoundations.linearHomSourceShiftIso_hom_apply
#print axioms GLCFoundations.linearHomSourceShiftIso_naturality_target
#print axioms GLCFoundations.linearHomTargetShiftIso_naturality_source
#print axioms GLCFoundations.mappingInTarget_sourceShiftIso
#print axioms GLCFoundations.linearHomSourceShiftIso_one_id_component
#print axioms GLCFoundations.dgShiftHomMap
#print axioms GLCFoundations.dgShiftHomMap_apply
#print axioms GLCFoundations.dgShiftHomMap_ofHom
#print axioms GLCFoundations.cochainDgShift
#print axioms GLCFoundations.dgShiftHomMap_isIso
#print axioms GLCFoundations.cochainDgShift_isQuasiEquivalence
#print axioms GLCFoundations.dgShiftAddIso
#print axioms GLCFoundations.dgShiftAddIso_naturality
#print axioms GLCFoundations.dgShiftAddIso_inv_naturality
#print axioms GLCFoundations.dgShiftZeroIso
#print axioms GLCFoundations.dgShiftZeroIso_naturality
#print axioms GLCFoundations.dgShiftAddIsoOfEq
#print axioms GLCFoundations.dgShiftAddIso_assoc
#print axioms GLCFoundations.dgShiftAddIso_zero_add
#print axioms GLCFoundations.dgShiftAddIso_add_zero
#print axioms GLCFoundations.precompose_add
#print axioms GLCFoundations.postcompose_add
#print axioms GLCFoundations.precompose_zero
#print axioms GLCFoundations.postcompose_zero
#print axioms GLCFoundations.linearHomTargetBiprodIso
#print axioms GLCFoundations.linearHomTargetBiprodIso_hom_fst
#print axioms GLCFoundations.linearHomTargetBiprodIso_hom_snd
#print axioms GLCFoundations.linearHomTargetBiprodIso_inl_inv
#print axioms GLCFoundations.linearHomTargetBiprodIso_inr_inv
#print axioms GLCFoundations.linearHomSourceBiprodIso
#print axioms GLCFoundations.linearHomSourceBiprodIso_hom_fst
#print axioms GLCFoundations.linearHomSourceBiprodIso_hom_snd
#print axioms GLCFoundations.linearHomSourceBiprodIso_inl_inv
#print axioms GLCFoundations.linearHomSourceBiprodIso_inr_inv
#print axioms GLCFoundations.linearHomTargetBiprodIso_naturality_source
#print axioms GLCFoundations.linearHomSourceBiprodIso_naturality_target
#print axioms GLCFoundations.fieldHomotopyQuasiIso_le_isomorphisms
#print axioms GLCFoundations.dgRestrictionHZero_map_eq
#print axioms GLCFoundations.splitFieldHZeroEquivalence
#print axioms GLCFoundations.fieldQh_isEquivalence
#print axioms GLCFoundations.fieldDgHZeroDerivedEquivalence
#print axioms GLCFoundations.splitFieldHZeroDerivedEquivalence
#print axioms GLCFoundations.fieldChainToDgHZero
#print axioms GLCFoundations.fieldDgHZeroDerivedComparisonIso

section MooreSmoke
open GLCFoundations GLCFoundations.Moore Simplicial

-- A based edge of scalar one over ℚ has no triangle to the zero edge.
example :
    ∃ e : basedEdges (fieldMappingSimplices ℚ),
      fieldMappingEdgeScalar ℚ e = 1 ∧
      ¬ ∃ t : (fieldMappingSimplices ℚ) _⦋2⦌,
        ((fieldMappingSimplices ℚ).δ 0).hom t = e.val ∧
        ((fieldMappingSimplices ℚ).δ 1).hom t = 0 ∧
        ((fieldMappingSimplices ℚ).δ 2).hom t = 0 := by
  obtain ⟨e, he⟩ := fieldMappingEdgeScalar_surjective ℚ 1
  refine ⟨e, he, ?_⟩
  intro ht
  have h := (edgeClass_eq_iff_triangle (fieldMappingSimplices ℚ) e 0).mpr ht
  have hs := congrArg (normalizedFieldMappingH1Iso ℚ).hom.hom h
  change fieldMappingEdgeScalar ℚ e = fieldMappingEdgeScalar ℚ 0 at hs
  rw [he, map_zero] at hs
  exact one_ne_zero hs

end MooreSmoke

section MappingHZeroSmoke
open GLCFoundations GLCFoundations.Moore

local notation "U" => unitComplex ℚ
local notation "Q" => HomotopyCategory.quotient (ModuleCat ℚ) (ComplexShape.up ℤ)

-- The identity vertex of ℚ[0] gives the identity in the homotopy category
-- and is detected by its action on cohomology.
private theorem identityVertexSmoke :
    let z := vertexClass (mappingModule ℚ U U) ((vertexHomEquiv ℚ U U).symm (𝟙 U))
    normalizedHomotopyEquiv ℚ U U z = 𝟙 ((Q).obj U) ∧ z ≠ 0 := by
  intro z
  have hz : normalizedHomotopyEquiv ℚ U U z = (Q).map (𝟙 U) := by
    unfold z
    rw [normalizedHomotopyEquiv_vertex, LinearEquiv.apply_symm_apply]
  refine ⟨hz.trans ((Q).map_id U), ?_⟩
  intro h
  have hq : (Q).map (𝟙 U) = (Q).map (0 : U ⟶ U) := by
    rw [← hz, h, map_zero, Functor.map_zero]
  have he := (HomotopyCategory.homotopyOfEq _ _ hq).homologyMap_eq 0
  rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at he
  let e : (U).homology 0 ≅ ModuleCat.of ℚ ℚ :=
    HomologicalComplex.singleObjHomologySelfIso _ 0 (ModuleCat.of ℚ ℚ)
  have h1 : e.inv.hom 1 = 0 := congrArg (fun f => ModuleCat.Hom.hom f (e.inv.hom 1)) he
  exact one_ne_zero (e.symm.toLinearEquiv.injective (h1.trans (map_zero e.symm.toLinearEquiv).symm))

open CategoryTheory.Limits

-- Compose the first inclusion of ℚ[0] into ℚ[0] ⊞ ℚ[0] with each projection.
example :
    let i := mappingClass ℚ U (U ⊞ U) biprod.inl
    let p := mappingClass ℚ (U ⊞ U) U biprod.fst
    let q := mappingClass ℚ (U ⊞ U) U biprod.snd
    normalizedComp ℚ U (U ⊞ U) U i p = normalizedId ℚ U ∧
      normalizedComp ℚ U (U ⊞ U) U i q = 0 ∧
      normalizedComp ℚ U (U ⊞ U) U i p ≠ normalizedComp ℚ U (U ⊞ U) U i q := by
  dsimp only
  rw [normalizedComp_mappingClass, normalizedComp_mappingClass, biprod.inl_fst, biprod.inl_snd,
    map_zero]
  exact ⟨rfl, rfl, identityVertexSmoke.2⟩

end MappingHZeroSmoke

section MappingHOneSmoke
open GLCFoundations GLCFoundations.Moore Simplicial

local notation "U" => unitComplex ℚ
local notation "V" => singleAt (ModuleCat.of ℚ ℚ) (-1)
local notation "X" => mappingModule ℚ U V

-- Doubling the source acts nontrivially on an actual degree-one simplex.
-- No Moore triangle relates the resulting edge to its original representative.
example :
    ∃ e : basedEdges X, fieldMappingEdgeScalar ℚ e = 1 ∧
      let d := mapBasedEdge X ((simplicialMapping ℚ).map ((𝟙 U + 𝟙 U).op, 𝟙 V)) e
      normalizedShiftedHomEquiv ℚ U V 1 (edgeClass X d) =
        normalizedShiftedHomEquiv ℚ U V 1 (edgeClass X e) +
        normalizedShiftedHomEquiv ℚ U V 1 (edgeClass X e) ∧
      ¬ ∃ t : (X) _⦋2⦌, ((X).δ (0 : Fin 3)).hom t = d.val ∧ ((X).δ (1 : Fin 3)).hom t = e.val ∧
        ((X).δ (2 : Fin 3)).hom t = 0 := by
  obtain ⟨e, he⟩ := fieldMappingEdgeScalar_surjective ℚ 1
  refine ⟨e, he, ?_⟩
  intro d
  have hd : normalizedShiftedHomEquiv ℚ U V 1 (edgeClass X d) =
      normalizedShiftedHomEquiv ℚ U V 1 (edgeClass X e) +
      normalizedShiftedHomEquiv ℚ U V 1 (edgeClass X e) := by
    unfold d
    rw [basedEdgeShiftedHom_naturality, Functor.map_add, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.comp_id, Preadditive.add_comp, Category.id_comp]
  refine ⟨hd, ?_⟩
  intro ht
  have h := congrArg (normalizedShiftedHomEquiv ℚ U V 1) ((edgeClass_eq_iff_triangle X d e).mpr ht)
  rw [hd, add_eq_left] at h
  have hz : edgeClass X e = 0 := by
    apply (normalizedShiftedHomEquiv ℚ U V 1).injective
    rw [map_zero]
    exact h
  change (normalizedFieldMappingH1Iso ℚ).hom.hom (edgeClass X e) = 1 at he
  rw [hz, map_zero] at he
  exact zero_ne_one he

end MappingHOneSmoke

section MappingActionsSmoke
open GLCFoundations GLCFoundations.Moore Simplicial

local notation "U" => unitComplex ℚ
local notation "V" => singleAt (ModuleCat.of ℚ ℚ) (-1)
local notation "X" => mappingModule ℚ U V

-- Both arguments vary. The map on actual edges multiplies the scalar by 2 · 3.
example :
    ∃ e : basedEdges X, fieldMappingEdgeScalar ℚ e = 1 ∧
      fieldMappingEdgeScalar ℚ (mapBasedEdge X (Y := X)
        ((simplicialMapping ℚ).map (((2 : ℚ) • 𝟙 U).op, (3 : ℚ) • 𝟙 V)) e) = 6 := by
  obtain ⟨e, he⟩ := fieldMappingEdgeScalar_surjective ℚ 1
  refine ⟨e, he, ?_⟩
  change (normalizedFieldMappingH1Iso ℚ).hom.hom (edgeClass X (mapBasedEdge X (Y := X)
    ((simplicialMapping ℚ).map (((2 : ℚ) • 𝟙 U).op, (3 : ℚ) • 𝟙 V)) e)) = 6
  change (normalizedFieldMappingH1Iso ℚ).hom.hom (edgeClass X e) = 1 at he
  rw [normalizedActions_edgeClass, normalizedActions_apply]
  simp only [map_smul, LinearMap.smul_apply]
  rw [show mappingClass ℚ U U (𝟙 U) = normalizedId ℚ U from rfl,
    show mappingClass ℚ V V (𝟙 V) = normalizedId ℚ V from rfl,
    normalizedPre_id, normalizedPost_id, he]
  norm_num

open CochainComplex
local notation "T" => mappingCone (𝟙 V)

-- Postcomposing a scalar-one edge with the inclusion into Cone(id) gives
-- a boundary. The contraction supplies the nullhomotopy of the inclusion.
example :
    mappingCone.inr (𝟙 V) ≠ 0 ∧
    ∃ e : basedEdges X, fieldMappingEdgeScalar ℚ e = 1 ∧
      ∃ t : (mappingModule ℚ U T) _⦋2⦌,
        ((mappingModule ℚ U T).δ (0 : Fin 3)).hom t =
          (mapBasedEdge X (Y := mappingModule ℚ U T)
            ((simplicialMapping ℚ).map ((𝟙 U).op, mappingCone.inr (𝟙 V))) e).val ∧
        ((mappingModule ℚ U T).δ (1 : Fin 3)).hom t = 0 ∧
        ((mappingModule ℚ U T).δ (2 : Fin 3)).hom t = 0 := by
  constructor
  · intro h
    have hz : 𝟙 ((V).X (-1)) = 0 := by
      rw [← mappingCone.inr_f_snd_v (𝟙 V) (-1), h, HomologicalComplex.zero_f, Limits.zero_comp]
    exact one_ne_zero (show (1 : ℚ) = 0 from congrArg (fun f => f.hom (1 : ℚ)) hz)
  obtain ⟨e, he⟩ := fieldMappingEdgeScalar_surjective ℚ 1
  obtain ⟨h⟩ := (cone_contractible_iff_isIso_quotient_map (𝟙 V)).mpr (by
    rw [CategoryTheory.Functor.map_id]
    infer_instance)
  have hb : Homotopy (mappingCone.inr (𝟙 V)) 0 := by
    simpa only [Category.comp_id, Limits.comp_zero] using h.compLeft (mappingCone.inr (𝟙 V))
  exact ⟨e, he, normalizedActions_edge_null ℚ (𝟙 U) hb e⟩

end MappingActionsSmoke

section MappingProductSmoke
open GLCFoundations GLCFoundations.Moore

local notation "U" => unitComplex ℚ
local notation "V" => (U)⟦(1 : ℤ)⟧
local notation "W" => (V)⟦(1 : ℤ)⟧

-- Based edges realizing the two inverse shift cancellations have nonzero
-- product in H₂ of the mapping module from ℚ[0] to its double shift.
example :
    ∃ (e : basedEdges (mappingModule ℚ U V)) (d : basedEdges (mappingModule ℚ V W)),
      normalizedProduct ℚ 1 1 U V W (edgeClass (mappingModule ℚ V W) d)
        (edgeClass (mappingModule ℚ U V) e) ≠ 0 := by
  refine exists_basedEdges_product_ne_zero ℚ U V W
    (shiftShiftNeg U (1 : ℤ)).symm (shiftShiftNeg V (1 : ℤ)).symm ?_
  intro hid
  apply identityVertexSmoke.2
  apply (normalizedHomotopyEquiv ℚ U U).injective
  rw [map_zero]
  exact identityVertexSmoke.1.trans hid

end MappingProductSmoke

section AffineStalkSmoke
open GLCAffineLineStalk ModuleCat AlgebraicGeometry

private noncomputable def polynomialGenericPoint : PrimeSpectrum.Top (Polynomial ℚ) :=
  ⟨⊥, Ideal.bot_prime⟩

private noncomputable def polynomialGenericDenominator : polynomialGenericPoint.asIdeal.primeCompl :=
  ⟨Polynomial.X, by
    change (Polynomial.X : Polynomial ℚ) ∉ (⊥ : Ideal (Polynomial ℚ))
    exact fun h => Polynomial.X_ne_zero (Ideal.mem_bot.mp h)⟩

-- Test 3/X in the actual stalk at the generic point of the affine line.
example :
    frameStalkEquiv (M := ModuleCat.of (Polynomial ℚ) (Polynomial ℚ))
      polynomialGenericPoint (LinearEquiv.refl (Polynomial ℚ) (Polynomial ℚ))
      (stalkFraction (ModuleCat.of (Polynomial ℚ) (Polynomial ℚ)) polynomialGenericPoint
        (Polynomial.C 3) polynomialGenericDenominator) =
      IsLocalization.mk' (Localization.AtPrime polynomialGenericPoint.asIdeal)
        (Polynomial.C 3) polynomialGenericDenominator :=
  frameStalkEquiv_fraction _ _ _ _

end AffineStalkSmoke

section AffineOperatorSmoke
open GLCAffineOperator

-- This input is the inverse coordinate, not in the image of the polynomial generator.
-- Check the commutator on it as well as the derivative of the inverse.
example :
    let x : AwayX ℚ := algebraMap (Polynomial ℚ) (AwayX ℚ) Polynomial.X
    let u : AwayX ℚ := IsLocalization.Away.invSelf (S := AwayX ℚ) (Polynomial.X : Polynomial ℚ)
    derivAwayX ℚ (x * u) - x * derivAwayX ℚ u = u := by
  exact LinearMap.congr_fun (derivAwayX_commutator ℚ) _

example :
    let u : AwayX ℚ := IsLocalization.Away.invSelf (S := AwayX ℚ) (Polynomial.X : Polynomial ℚ)
    derivAwayX ℚ u = -u^2 :=
  derivAwayX_apply_invX ℚ

end AffineOperatorSmoke

section TorusSmoke
open GLC1.Torus MvPolynomial DualNumber

-- The first coordinate ε squares to zero but is detected by an invariant.
example :
    let A : (Fin 2 → ℚ[ε]) →ₗ[ℚ[ε]] ℚ[ε] := (ε : ℚ[ε]) • LinearMap.proj 0
    ¬ ∀ p : MvPolynomial (Fin 2) ℚ, IsInvariant p →
      aeval (fun i => A (Pi.single i 1)) p = aeval (0 : Fin 2 → ℚ[ε]) p := by
  intro A h
  have hz := (chevalley_eq_zero_iff ℚ A).mp h
  have he := LinearMap.congr_fun hz (fun _ => 1)
  have he' : (ε : ℚ[ε]) = 0 := by simpa [A] using he
  exact one_ne_zero (show (1 : ℚ) = 0 from congrArg TrivSqZeroExt.snd he')

end TorusSmoke

section TorusCoordinatesSmoke
open GLC1.Torus MvPolynomial DualNumber

-- The sign from inversion gives a change of frame in rank two.
example (A : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) :
    (∀ p : MvPolynomial (Fin 2) ℚ, IsInvariant p →
      aeval (fun j => A (-Pi.single j 1)) p = aeval (0 : Fin 2 → ℚ) p) ↔ A = 0 :=
  (chevalley_changeBasis_iff ℚ (LinearEquiv.neg (M := Fin 2 → ℚ) ℚ) A).trans
    (chevalley_eq_zero_iff ℚ A)

-- Reduction modulo ε sends a nonzero rank-one covector to the zero fiber.
example :
    let A : (Unit → ℚ[ε]) →ₗ[ℚ[ε]] ℚ[ε] := (ε : ℚ[ε]) • LinearMap.proj ()
    let φ := TrivSqZeroExt.fstHom ℚ ℚ ℚ
    A ≠ 0 ∧ ∀ p : MvPolynomial Unit ℚ, IsInvariant p →
      aeval (fun j => baseChangeCovector φ A (Pi.single j 1)) p = aeval (0 : Unit → ℚ) p := by
  intro A φ
  constructor
  · intro h
    have he : (ε : ℚ[ε]) = 0 := by simpa [A] using LinearMap.congr_fun h (fun _ => 1)
    exact one_ne_zero (show (1 : ℚ) = 0 from congrArg TrivSqZeroExt.snd he)
  · apply (chevalley_eq_zero_iff ℚ _).mpr
    apply (LinearEquiv.piRing ℚ ℚ Unit ℚ).injective
    funext j
    simp [baseChangeCovector_single, A, φ]

end TorusCoordinatesSmoke

section TorusDescentSmoke
open GLC1.Torus Opposite

-- With a nontrivial ring of global sections the unit section cannot pass the local test everywhere.
example {C : Type} [SmallCategory C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{0}) [∀ V, Algebra ℚ (O.val.obj V)]
    {X : C} [Nontrivial (O.val.obj (op X))] {I : Type} {U : I → C}
    (f : ∀ i, U i ⟶ X) (hf : Sieve.ofArrows U f ∈ J X) :
    let M := SheafOfModules.unit ((sheafCompose J (forget₂ CommRingCat RingCat)).obj O)
    let e := fun (S : Type) [CommRing S] =>
      (LinearMap.ringLmapEquivSelf S S S).symm.trans
        (LinearEquiv.arrowCongr (LinearEquiv.funUnique Unit S S).symm (LinearEquiv.refl S S))
    ¬ ∀ i, InChevalleyZeroFiber ℚ
      (e (O.val.obj (op (U i))) (M.val.map (f i).op (1 : O.val.obj (op X)))) := by
  intro M e h
  exact (one_ne_zero : (1 : O.val.obj (op X)) ≠ 0) ((chevalley_on_cover_iff ℚ O M f hf
    (fun i => e (O.val.obj (op (U i)))) (1 : O.val.obj (op X))).mp h)

end TorusDescentSmoke

namespace TorusAssociatedSmoke
open GLC1.Torus Opposite

-- Use two frames on the same open of the one-point site.
abbrev point := Discrete.mk ()
abbrev O : Sheaf (⊥ : GrothendieckTopology (Discrete Unit)) CommRingCat.{0} :=
  ⟨(Functor.const _).obj (CommRingCat.of ℚ), Presheaf.isSheaf_bot _⟩

def T : TorusAction O Unit where
  P := ⟨(Functor.const _).obj (Unit → ℚˣ), Presheaf.isSheaf_bot _⟩
  act (p g : Unit → ℚˣ) := p * g
  one (p : Unit → ℚˣ) := mul_one p
  mul (p g h : Unit → ℚˣ) := mul_assoc p g h
  res _ _ _ := rfl
  unique (p q : Unit → ℚˣ) := ⟨p⁻¹ * q, mul_inv_cancel_left p q, fun (g : Unit → ℚˣ) hg => by
    change p * g = q at hg
    rw [← hg, inv_mul_cancel_left]⟩

def p (i : Bool) : T.P.val.obj (op point) :=
  fun _ => if i then (-1 : ℚˣ) else 1

example : T.transition (p false) (p true) () = (-1 : ℚˣ) := by
  have h := congrFun (T.act_transition (p false) (p true)) ()
  change 1 * T.transition (p false) (p true) () = (-1 : ℚˣ) at h
  exact (one_mul _).symm.trans h

-- The transition is −1 but the covectors must agree, without a sign.
example (A : Bool → (Unit → ℚ) →ₗ[ℚ] ℚ) :
    T.Matches (fun _ : Bool => 𝟙 point) p A ↔ A false = A true := by
  let f : Bool → (point ⟶ point) := fun _ => 𝟙 point
  have hf : Sieve.ofArrows (fun _ => point) f ∈ (⊥ : GrothendieckTopology _) point := by
    rw [Sieve.id_mem_iff_eq_top.mp (Sieve.ofArrows_mk _ f false)]
    exact GrothendieckTopology.top_mem _ _
  rw [T.matches_iff_existsUnique f hf p A]
  let e := coadjointFrame O Unit point
  change (∃! v, ∀ i, e v = A i) ↔ _
  constructor
  · rintro ⟨v, h, _⟩
    exact (h false).symm.trans (h true)
  · intro h
    refine ⟨e.symm (A false), ?_, ?_⟩
    · intro i
      rw [e.apply_symm_apply]
      cases i
      · rfl
      · exact h
    · exact fun v hv => e.eq_symm_apply.mpr (hv false)

def pointCover {I : Type} (i : I) (q : I → T.P.val.obj (op point)) : FramedCover T point where
  I := I
  U _ := point
  f _ := 𝟙 point
  covers := by
    have h := Sieve.ofArrows_mk (fun _ : I => point) (fun _ => 𝟙 point) i
    rw [Sieve.id_mem_iff_eq_top.mp h]
    exact GrothendieckTopology.top_mem _ _
  frame := q

-- Refine the +1 frame to both the +1 and −1 frames of the same point.
def single := pointCover () (fun _ => p false)
def pair := pointCover false p

-- The unit covector still evaluates to +1 in the second frame.
example :
    let A := single.sectionEquiv (fun _ => (1 : ℚ))
    let B : (Unit → ℚ) →ₗ[ℚ] ℚ := (single.changeCover pair A).val true
    B (fun _ => 1) = 1 := by
  intro A B
  unfold B
  rw [single.changeCover_refine pair A () true (𝟙 point) (Category.id_comp _)]
  unfold A
  rw [single.sectionEquiv_apply, coadjointFrame_restrict]
  change (LinearEquiv.piRing ℚ ℚ Unit ℚ).symm (fun _ => 1) (fun _ => 1) = 1
  simp [LinearEquiv.piRing_symm_apply]

end TorusAssociatedSmoke

namespace TorusRestrictionSmoke
open GLC1.Torus Opposite

-- A two-object site with a genuine change of scalars.
def rings : Bool → CommRingCat.{0}ᵒᵖ
  | true => op (CommRingCat.of (ℚ × ℚ))
  | false => op (CommRingCat.of ℚ)

abbrev Site := InducedCategory _ rings
abbrev X : Site := true
abbrev Y : Site := false

def g : Y ⟶ X := (CommRingCat.ofHom (RingHom.snd ℚ ℚ)).op

abbrev O : Sheaf (⊥ : GrothendieckTopology Site) CommRingCat.{0} :=
  ⟨(inducedFunctor rings).leftOp, Presheaf.isSheaf_bot _⟩

-- The trivial rank-one torsor, with restriction on units.
def units : Siteᵒᵖ ⥤ Type where
  obj V := (O.val.obj V)ˣ
  map f := Units.map (O.val.map f).hom.toMonoidHom
  map_id V := by funext p; apply Units.ext; rfl
  map_comp f h := by funext p; apply Units.ext; rfl

def T : TorusAction O Unit where
  P := ⟨units, Presheaf.isSheaf_bot _⟩
  act {V} (p : (O.val.obj (op V))ˣ) a := p * a ()
  one {V} (p : (O.val.obj (op V))ˣ) := mul_one p
  mul {V} (p : (O.val.obj (op V))ˣ) a b := mul_assoc p (a ()) (b ())
  res f p a := map_mul (Units.map (O.val.map f.op).hom.toMonoidHom) _ _
  unique {V} (p q : (O.val.obj (op V))ˣ) :=
    ⟨fun _ => p⁻¹ * q, mul_inv_cancel_left p q, fun a ha => by
      funext i
      change p * a () = q at ha
      cases i
      rw [← ha, inv_mul_cancel_left]⟩

def cover (V : Site) {I : Type} (i : I) (p : I → (O.val.obj (op V))ˣ) : FramedCover T V where
  I := I
  U _ := V
  f _ := 𝟙 V
  covers := by
    have h := Sieve.ofArrows_mk (fun _ : I => V) (fun _ => 𝟙 V) i
    rw [Sieve.id_mem_iff_eq_top.mp h]
    exact GrothendieckTopology.top_mem _ _
  frame := p

def D := cover X false (fun b => if b then -1 else 1)
def E := cover Y () (fun _ => 1)

def liftChart (b : Bool) : FramedCover.ChartLift D E g where
  index _ := b
  arrow _ := g
  comm _ := (Category.comp_id g).trans (Category.id_comp g).symm

-- Both lifts give the same semilinear map even though the frames differ.
example : (liftChart false).restrict = (liftChart true).restrict :=
  (liftChart false).restrict_independent _

-- Gluing after chartwise restriction sends (2, 3) to the second coefficient.
example :
    let s : (coordinateSheaf O Unit).val.obj (op X) := fun _ => ((2, 3) : ℚ × ℚ)
    E.sectionEquiv.symm ((liftChart true).restrict (D.sectionEquiv s)) = (fun _ => (3 : ℚ)) := by
  intro s
  rw [(liftChart true).glue_restrict, D.sectionEquiv.symm_apply_apply]
  rfl

end TorusRestrictionSmoke

section TorusHorizontalSmoke
open GLC1.Torus GLC1.Torus.AffineLine Polynomial

-- The constant unit covector is horizontal and fails the zero-fiber test at 2.
example :
    let e := LinearEquiv.piRing ℚ[X] ℚ[X] Unit ℚ[X]
    let A := e.symm (fun _ => 1)
    ¬ InChevalleyZeroFiber ℚ (baseChangeCovector (aeval (2 : ℚ)) A) := by
  intro e A
  have hc : (fun i => A (Pi.single i 1)) = (fun _ => 1) := e.apply_symm_apply _
  have h : connection ℚ Unit (fun i => A (Pi.single i 1)) = 0 := by
    rw [hc]
    simpa using connection_constant (fun _ : Unit => (1 : ℚ))
  rw [chevalley_at_iff _ A h]
  intro hz
  have := congrFun hc ()
  simp [hz] at this

-- X − a passes the same test at a, yet its derivative is 1.
example (a : ℚ) :
    let e := LinearEquiv.piRing ℚ[X] ℚ[X] Unit ℚ[X]
    let A := e.symm (fun _ => X - C a)
    baseChangeCovector (aeval a) A = 0 ∧
      InChevalleyZeroFiber ℚ (baseChangeCovector (aeval a) A) ∧
      connection ℚ Unit (fun i => A (Pi.single i 1)) ≠ 0 ∧ A ≠ 0 := by
  intro e A
  have hc : (fun i => A (Pi.single i 1)) = (fun _ => X - C a) := e.apply_symm_apply _
  have h : connection ℚ Unit (fun i => A (Pi.single i 1)) ≠ 0 := by
    rw [hc]
    intro hz
    have hd := (horizontal_iff_derivative _).mp hz ()
    simp at hd
  have hev : baseChangeCovector (aeval a) A = 0 := by
    apply (LinearEquiv.piRing ℚ ℚ Unit ℚ).injective
    funext i
    have hi : A (Pi.single i 1) = X - C a := congrFun hc i
    simp [baseChangeCovector_single, hi]
  exact ⟨hev, (chevalley_eq_zero_iff ℚ _).mpr hev, h,
    fun hz => h (by rw [hz]; exact map_zero _)⟩

end TorusHorizontalSmoke

section TorusPuncturedSmoke
open GLC1.Torus.PuncturedLine GLCAffineOperator Polynomial

local notation "uX" => IsLocalization.Away.invSelf (S := AwayX ℚ) (X : ℚ[X])

-- The inverse coordinate really lies outside the polynomial image.
example : uX ∉ Set.range (algebraMap ℚ[X] (AwayX ℚ)) := by
  rintro ⟨p, hp⟩
  have h : X * p = 1 := by
    apply polynomial_injective
    rw [map_mul, hp, IsLocalization.Away.mul_invSelf, map_one]
  have hc := coeff_X_mul_zero p
  rw [h, coeff_one_zero] at hc
  exact one_ne_zero hc

-- The inverse coordinate has nonzero derivative. Subtracting 1 gives
-- a section vanishing at 1 that fails the horizontal test.
example :
    derivAwayX ℚ uX ≠ 0 ∧ evalAt 1 one_ne_zero (uX - 1) = 0 ∧
      derivAwayX ℚ (uX - 1) ≠ 0 := by
  have h : derivAwayX ℚ uX ≠ 0 := by
    intro hz
    have he := congrArg (evalAt (1 : ℚ) one_ne_zero) hz
    simp [derivAwayX_apply_invX, evalAt_invX] at he
  exact ⟨h, by simp [evalAt_invX], by simpa using h⟩

-- A horizontal tuple over the localized ring is determined at 2.
example (s : Bool → AwayX ℚ) (hs : coordinateDerivative ℚ Bool s = 0) :
    (fun i => evalAt (2 : ℚ) (by decide) (s i)) = 0 ↔ s = 0 :=
  eval_zero_iff _ _ s hs

-- X − X⁻¹ vanishes at 1, but its differential has coefficient 2 there.
open KaehlerDifferential in
example :
    let x := algebraMap ℚ[X] (AwayX ℚ) X
    let f := x - uX
    let d := D ℚ (AwayX ℚ)
    evalAt 1 one_ne_zero f = 0 ∧ d f = (1 + uX ^ 2) • d x ∧
      evalAt 1 one_ne_zero (kaehlerEquiv ℚ (d f)) = 2 ∧ d f ≠ 0 := by
  intro x f d
  have hf : d f = (1 + uX ^ 2) • d x := by
    have hu : d uX = -(uX ^ 2) • d x := D_invX ℚ
    rw [show f = x - uX from rfl, map_sub, hu, neg_smul, sub_neg_eq_add, add_smul, one_smul]
  have he : evalAt 1 one_ne_zero (kaehlerEquiv ℚ (d f)) = 2 := by
    rw [hf, map_smul]
    have hx : kaehlerEquiv ℚ (d x) = 1 :=
      (kaehlerEquiv_D x).trans (derivAwayX_apply_X ℚ)
    simp [hx, evalAt_invX, one_add_one_eq_two]
  refine ⟨by simp [f, x, evalAt_polynomial, evalAt_invX], hf, he, ?_⟩
  intro hz
  rw [hz, map_zero, map_zero] at he
  exact (by decide : (0 : ℚ) ≠ 2) he

end TorusPuncturedSmoke

section TorusLogarithmicSmoke
open GLC1.Torus.PuncturedLine GLCAffineOperator Polynomial

local notation "uX" => IsLocalization.Away.invSelf (S := AwayX ℚ) (X : ℚ[X])

-- Every nonzero constant fails the horizontal test, while X⁻¹ passes it.
example (c : ℚ) (hc : c ≠ 0) :
    logConnection ℚ (algebraMap ℚ (AwayX ℚ) c) ≠ 0 ∧ logConnection ℚ uX = 0 :=
  ⟨fun h => hc ((logConnection_constant_iff c).mp h), logConnection_invX ℚ⟩

-- At 2 the horizontal frame evaluates to 1/2, and value 3 extends to 6/X.
example :
    let e := logHorizontalEval (2 : ℚ) (by decide)
    e ⟨uX, logConnection_invX ℚ⟩ = (2 : ℚ)⁻¹ ∧
      (e.symm 3).val = (6 : ℚ) • uX := by
  intro e
  constructor
  · exact evalAt_invX 2 (by decide)
  · unfold e
    rw [logHorizontalEval_symm, show (2 : ℚ) * 3 = 6 by norm_num]

end TorusLogarithmicSmoke

section TorusResidueSmoke
open GLC1.Torus.PuncturedLine GLCAffineOperator Polynomial

local notation "uX" => IsLocalization.Away.invSelf (S := AwayX ℚ) (X : ℚ[X])

-- The same inverse coordinate is horizontal at residue 1 but not at 1/2.
example : residueConnection (1 : ℚ) uX = 0 ∧ residueConnection (1 / 2 : ℚ) uX ≠ 0 := by
  constructor
  · rw [residueConnection_one, logConnection_invX]
  · intro h
    have hz := LinearMap.ker_eq_bot'.mp ker_residue_half uX h
    have he := congrArg (evalAt (1 : ℚ) one_ne_zero) hz
    simp [evalAt_invX] at he

-- The two Laurent exponents in (X + 1)/X impose incompatible residues.
example (r : ℚ) : residueConnection r (1 + uX) ≠ 0 := by
  have hp : (1 + uX) * algebraMap ℚ[X] (AwayX ℚ) X ^ 1 =
      algebraMap ℚ[X] (AwayX ℚ) (X + 1) := by
    rw [pow_one, add_mul, one_mul, mul_comm uX, IsLocalization.Away.mul_invSelf, map_add, map_one]
  intro h
  have hc := (residue_zero_iff_coeff r _ 1 _ hp).mp h
  have h₀ : r = 1 := by simpa using hc 0 (by simp)
  have h₁ := hc 1 (by simp [coeff_one])
  norm_num [h₀] at h₁

end TorusResidueSmoke

section TorusHalfSmoke
open GLC1.Torus.PuncturedLine GLCAffineOperator Polynomial

-- Exponent −1 has weight −1/2. A primitive for X⁻¹ dX/X is −2 X⁻¹.
example :
    let u := IsLocalization.Away.invSelf (S := AwayX ℚ) (X : ℚ[X])
    logCoeff (residueConnection (1 / 2 : ℚ) ((-2 : ℚ) • u)) = u := by
  intro u
  have h := half_monomial 0 1
  simp only [pow_zero, pow_one, one_mul] at h
  unfold u
  rw [map_smul, map_smul, h, smul_smul]
  norm_num

-- A different residue, −3/2, and a positive exponent give the weight −1/2.
example :
    let x := algebraMap ℚ[X] (AwayX ℚ) (X : ℚ[X])
    logCoeff (residueConnection (-3 / 2 : ℚ) x) = (-1 / 2 : ℚ) • x := by
  intro x
  have h := residue_logCoeff_monomial (-3 / 2 : ℚ) 1 0
  norm_num at h ⊢
  exact h

-- Residue zero has a resonant constant term, but the support of X avoids it.
example :
    logCoeff (residueConnection (0 : ℚ) (residuePrimitive 0 (X : ℚ[X]) 0)) =
      algebraMap ℚ[X] (AwayX ℚ) (X : ℚ[X]) := by
  have h : ∀ i ∈ (X : ℚ[X]).support, (0 : ℚ) - ((0 : ℚ) - i) ≠ 0 := by
    intro i hi
    have hi' : i = 1 := by simpa only [support_X (R := ℚ) one_ne_zero, Finset.mem_singleton] using hi
    subst i
    norm_num
  simpa only [pow_zero, mul_one] using residuePrimitive_spec 0 (X : ℚ[X]) 0 h

-- The entire connection, not just its monomial coefficient, is bijective at 3/2.
example : Function.Bijective (residueConnection (3 / 2 : ℚ)) := by
  apply residue_bijective_of_nonintegral
  intro z hz
  have h : ((z - 1 : ℤ) : ℚ) = 1 / 2 := by
    rw [Int.cast_sub, Int.cast_one, hz]
    norm_num
  exact ((ker_residue_eq_bot_iff _).mp ker_residue_half (z - 1)) h

example : ¬ Function.Bijective (residueConnection (-2 : ℚ)) := by
  intro h
  exact (residue_bijective_iff _).mp h (-2) (by norm_num)

end TorusHalfSmoke

section AmitsurSmoke
open TensorProduct

-- Constants in the faithfully flat polynomial extension descend uniquely.
example (c : ℚ) :
    ∃! a : ℚ, algebraMap ℚ (MvPolynomial Unit ℚ) a = MvPolynomial.C c :=
  (GLCAmitsur.equalizer ℚ (MvPolynomial Unit ℚ) (MvPolynomial.C c)).mp
    (sub_eq_zero.mp (GLCAmitsur.delta_algebraMap ℚ (MvPolynomial Unit ℚ) c))

-- The two images of the polynomial coordinate are distinct.
private theorem polynomial_faces_ne : (1 : MvPolynomial Unit ℚ) ⊗ₜ[ℚ] (MvPolynomial.X () : MvPolynomial Unit ℚ) ≠
    (MvPolynomial.X () : MvPolynomial Unit ℚ) ⊗ₜ[ℚ] (1 : MvPolynomial Unit ℚ) := by
  intro h
  obtain ⟨a, ha, _⟩ := (GLCAmitsur.equalizer ℚ (MvPolynomial Unit ℚ) (MvPolynomial.X ())).mp h
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single () 1)) ha
  change MvPolynomial.coeff (Finsupp.single () 1) (MvPolynomial.C a) =
    MvPolynomial.coeff (Finsupp.single () 1) (MvPolynomial.X () : MvPolynomial Unit ℚ) at hc
  rw [MvPolynomial.coeff_X, MvPolynomial.coeff_C, if_neg ((Finsupp.single_ne_zero.mpr (one_ne_zero : (1 : ℕ) ≠ 0)).symm)] at hc
  exact zero_ne_one hc

-- The two actual scheme projections are distinguished by the coordinate.
open GLCAffineOverlapScheme in
example : first ℚ (MvPolynomial Unit ℚ) ≠ second ℚ (MvPolynomial Unit ℚ) := by
  intro h
  have e := AlgebraicGeometry.Spec.map_injective h
  apply polynomial_faces_ne
  exact (congrArg (fun f => CommRingCat.Hom.hom f (MvPolynomial.X ())) e).symm

open GLCAffineOverlapModule in
example :
    let P := MvPolynomial Unit ℚ
    let x : P := MvPolynomial.X ()
    let z : RightRing ℚ P := x ⊗ₜ[ℚ] (x ^ 2)
    rightEquiv ℚ P P (z ⊗ₜ[P] (3 : P)) =
      (show RightModule ℚ P P from x ⊗ₜ[ℚ] (x ^ 2 * (3 : P))) :=
  rightEquiv_tmul ℚ _ _ _ _ _

open GLCAffineOverlapSwap GLCAffineOverlapModule in
-- The action on the first factor on the left becomes action on the second on the right.
example :
    let B := MvPolynomial Unit ℚ
    let x : B := MvPolynomial.X ()
    let z : B ⊗[ℚ] B := x ⊗ₜ[ℚ] (1 : B)
    let y : B ⊗[ℚ] B := (1 : B) ⊗ₜ[ℚ] (x ^ 2)
    extensionSwap ℚ B B (z • (y ⊗ₜ[B] (3 : B))) =
      (show RightRing ℚ B from (x ^ 2) ⊗ₜ[ℚ] x) ⊗ₜ[B] (3 : B) := by
  dsimp only
  let B := MvPolynomial Unit ℚ
  let x : B := MvPolynomial.X ()
  let z : B ⊗[ℚ] B := x ⊗ₜ[ℚ] (1 : B)
  let y : B ⊗[ℚ] B := (1 : B) ⊗ₜ[ℚ] (x ^ 2)
  change extensionSwap ℚ B B (z • (y ⊗ₜ[B] (3 : B))) = _
  have h : ((z * y) ⊗ₜ[B] (3 : B) : (B ⊗[ℚ] B) ⊗[B] B) =
      z • (y ⊗ₜ[B] (3 : B)) := TensorProduct.smul_tmul' z y (3 : B)
  have hz : z * y = x ⊗ₜ[ℚ] (x ^ 2) := by
    dsimp only [z, y]
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [← h, hz, extensionSwap_tmul, ringSwap_tmul]


section RankOneHomSmoke
open TensorProduct GLCRankOneUnitCocycle GLCRankOneFrameChange GLCRankOneHom

local notation "R" => Polynomial ℚ
local notation "X" => (Polynomial.X : R)

private noncomputable def polynomialTrivial : Cocycle R R where
  coeff := 1
  normalized := by simp only [Units.val_one, map_one]
  cocycle := by
    change face12 R R 1 * face23 R R 1 = face13 R R 1
    change face12 R R ((1 : R) ⊗ₜ[R] (1 : R)) *
      face23 R R ((1 : R) ⊗ₜ[R] (1 : R)) = face13 R R ((1 : R) ⊗ₜ[R] (1 : R))
    rw [face12_tmul, face23_tmul, face13_tmul]
    change (1 : R ⊗[R] (R ⊗[R] R)) * 1 = 1
    exact mul_one (1 : R ⊗[R] (R ⊗[R] R))

local notation "I" => GLCAmitsurCoaction.invariants R R R (datum R R polynomialTrivial)

private theorem polynomialCompatible :
    Compatible R R polynomialTrivial polynomialTrivial X := by
  change (X ⊗ₜ[R] (1 : R)) * 1 = ((1 : R) ⊗ₜ[R] X) * 1
  rw [mul_one, mul_one]
  simpa only [smul_eq_mul, mul_one] using
    (TensorProduct.smul_tmul X (1 : R) (1 : R))

private noncomputable def polynomialXMap : I →ₗ[R] I :=
  X • LinearMap.id

-- Recover the coefficient of a separately defined noninvertible linear map.
example :
    (homEquiv R R polynomialTrivial polynomialTrivial polynomialXMap).val = X ∧ ¬IsUnit X := by
  have h : polynomialXMap =
      invariantMap R R polynomialTrivial polynomialTrivial X polynomialCompatible := by
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    change X * m.val = m.val * X
    exact mul_comm _ _
  constructor
  · change scalar R R polynomialTrivial polynomialTrivial polynomialXMap = X
    rw [h, scalar_invariantMap]
  · exact Polynomial.not_isUnit_X

end RankOneHomSmoke

section AffineReuseSmoke
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeHomEquiv GLCAffineTildeFunctor GLCAffineReuse
private abbrev MRES := ModuleCat.of ℤ (ZMod 3)
private noncomputable def negRES : tilde MRES ⟶ tilde MRES :=
  (sheafIso (LinearEquiv.neg (R := ℤ) (M := ZMod 3))).hom

-- The actual counit is epi for this nonfree associated sheaf, so its
-- global-section maps detect equality of the sheaf morphisms.
example (f : tilde MRES ⟶ tilde MRES) (h : globalMap f = globalMap negRES) :
    f = negRES := by
  letI := epi_evalGlobal_tilde MRES
  exact hom_ext_of_globalMap f negRES h

-- Change the source basis by -1; the negative localization map is still a localization.
example :
    let S := Submonoid.powers (Polynomial.X : Polynomial ℚ)
    let a := LocalizedModule.mkLinearMap S (Polynomial ℚ)
    IsLocalizedModule S (-a) := by
  let S := Submonoid.powers (Polynomial.X : Polynomial ℚ)
  let a := LocalizedModule.mkLinearMap S (Polynomial ℚ)
  change IsLocalizedModule S (-a)
  apply localized_of_square S a (-a) (LinearEquiv.neg (R := Polynomial ℚ) (M := Polynomial ℚ))
    (LinearEquiv.refl (Polynomial ℚ) _)
  apply LinearMap.ext
  intro x
  change a x = -a (-x)
  rw [map_neg, neg_neg]

-- The statement applies to actual restrictions to D(2) with a nonidentity sheaf isomorphism.
example :
    let G := tilde (ModuleCat.of ℚ ℚ)
    let i : PrimeSpectrum.basicOpen (2 : ℚ) ⟶ (⊤ : (Spec (CommRingCat.of ℚ)).Opens) :=
      homOfLE le_top
    IsLocalizedModule (Submonoid.powers (2 : ℚ)) (restrictOn G i) ↔
      IsLocalizedModule (Submonoid.powers (2 : ℚ)) (restrictOn G i) :=
  localizes_basicOpen_iff (sheafIso (LinearEquiv.neg (R := ℚ) (M := ℚ))) (2 : ℚ)
end AffineReuseSmoke

section AffinePullbackCoherenceSmoke
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineTildeFunctor
open GLCAffineTildeBaseChangeMap GLCAffinePullbackTower GLCAffinePullbackCoherence
private abbrev MPC := ModuleCat.of ℤ (ℤ × ZMod 3)
local notation "fPC" => Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))
local notation "gPC" => Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))
local notation "NPC" => GLCAffineLocalizedBaseChange.Over (S := ℚ) MPC
local notation "TPC" => GLCAffineLocalizedBaseChange.Over (S := ℚ × ℚ) MPC

-- The transpose includes both actual fraction maps, not just their source and target.
example :
    ((schemeAdj fPC).comp (schemeAdj gPC)).homEquiv (tilde MPC) (tilde TPC)
      ((pull gPC).map (pullToTensor (S := ℚ) MPC) ≫
        (pullToTensor (S := ℚ × ℚ) NPC ≫
          (sheafIso (cancelTensor (S := ℚ) (T := ℚ × ℚ) MPC)).hom)) =
    toPush (S := ℚ) MPC ≫ (push fPC).map
      (toPush (S := ℚ × ℚ) NPC ≫
        (push gPC).map (sheafIso (cancelTensor (S := ℚ) (T := ℚ × ℚ) MPC)).hom) :=
  iterated_pull_transpose (S := ℚ) (T := ℚ × ℚ) MPC

-- Direct and iterated canonical pullback agree for ℤ → ℚ → ℚ × ℚ.
example :
    (pull gPC).map (pullToTensor (S := ℚ) MPC) ≫
        (pullToTensor (S := ℚ × ℚ) NPC ≫
          (sheafIso (cancelTensor (S := ℚ) (T := ℚ × ℚ) MPC)).hom) =
    (GLCAffinePullbackTower.pullAlong (specTower (R := ℤ) (S := ℚ) (T := ℚ × ℚ))).hom.app
        (tilde MPC) ≫ pullToTensor (S := ℚ × ℚ) MPC :=
  @GLCAffinePullbackTowerPaths.tower_path ℤ ℚ (ℚ × ℚ) _ _ _ _ _ _ _ MPC

end AffinePullbackCoherenceSmoke

section AffinePullbackTowerSmoke
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineTildeFunctor
open GLCAffineTildeBaseChangeMap GLCAffinePullbackNatural GLCAffinePullbackTower
private abbrev MPT := ModuleCat.of ℤ (ℤ × ZMod 3)
local notation "fPT" => Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))
local notation "gPT" => Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))

-- Scalar cancellation sees both coordinates and the nontrivial intermediate scalar.
example :
    cancelTensor (S := ℚ) (T := ℚ × ℚ) MPT
      (((2, 3) : ℚ × ℚ) ⊗ₜ[ℚ] ((1/2 : ℚ) ⊗ₜ[ℤ] ((7, 1) : MPT))) =
      ((1, 3/2) : ℚ × ℚ) ⊗ₜ[ℤ] ((7, 1) : MPT) := by
  rw [cancelTensor_tmul]
  have h : (1/2 : ℚ) • ((2, 3) : ℚ × ℚ) = ((1, 3/2) : ℚ × ℚ) := by
    ext <;> norm_num
  rw [h]

private noncomputable def twicePT : MPT ⟶ MPT :=
  ModuleCat.ofHom (X := MPT) (Y := MPT) ((2 : ℤ) • LinearMap.id)

example :
    (tensorFunctor ℚ (ℚ × ℚ)).map ((tensorFunctor ℤ ℚ).map twicePT) ≫
        (cancelTensor (S := ℚ) (T := ℚ × ℚ) MPT).toModuleIso.hom =
      (cancelTensor (S := ℚ) (T := ℚ × ℚ) MPT).toModuleIso.hom ≫
        (tensorFunctor ℤ (ℚ × ℚ)).map twicePT :=
  cancelTensor_natural (S := ℚ) (T := ℚ × ℚ) twicePT

end AffinePullbackTowerSmoke

section SchemeModuleCompositionSmoke
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open GLCSchemeModulePullback GLCSchemeModuleComposition
local notation "gSC" => Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))
local notation "fSC" => Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))
local notation "USC" => PrimeSpectrum.basicOpen (2 : ℤ)
private noncomputable abbrev MSC :=
  SheafOfModules.unit (Spec (CommRingCat.of (ℚ × ℚ))).ringCatSheaf

-- Nonidentity base morphisms and a section with distinct, nonzero coordinates on D(2).
example :
    let x : ((push (gSC ≫ fSC)).obj MSC).val.obj (op USC) :=
      StructureSheaf.toOpen (ℚ × ℚ) ((gSC ≫ fSC) ⁻¹ᵁ USC) (1/2, 2/3)
    ((pushCompIso gSC fSC).hom.app MSC).val.app (op USC) x =
      StructureSheaf.toOpen (ℚ × ℚ) (gSC ⁻¹ᵁ (fSC ⁻¹ᵁ USC)) (1/2, 2/3) :=
  pushCompIso_app gSC fSC MSC USC _
end SchemeModuleCompositionSmoke

section AffinePullbackNaturalSmoke
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffineTildeFunctor GLCAffineTildeBaseChangeMap
open GLCAffineTildeHomUnique GLCAffinePullbackHom GLCAffinePullbackNatural
private abbrev APN := ZMod 3
private abbrev MPN := ModuleCat.of ℤ APN
private noncomputable def bPN : MPN ⟶ MPN :=
  ModuleCat.ofHom (X := MPN) (Y := MPN) ((2 : ℤ) • LinearMap.id)
local notation "UPN" => (⊤ : TopologicalSpace.Opens (PrimeSpectrum.Top ℤ))
local notation "VPN" => (⊤ : TopologicalSpace.Opens (PrimeSpectrum.Top APN))
local notation "TPN" => GLCAffineLocalizedBaseChange.Over (S := APN) MPN

-- Both base and module maps are nonidentity: Z → Z/3 and 1 ↦ 2.
example :
    ((tildeFunctor ℤ).map bPN ≫ toPush (S := APN) MPN).val.app
        (op UPN) (numerator MPN UPN 1) =
      numerator TPN VPN ((1 : APN) ⊗ₜ[ℤ] (2 : MPN)) := by
  rw [toPush_natural bPN]
  change ((tildeFunctor APN).map ((tensorFunctor ℤ APN).map bPN)).val.app (op VPN)
    ((toPush (S := APN) MPN).val.app (op UPN) (numerator MPN UPN 1)) = _
  rw [toPush_numerator]
  change GLCAffineTildeMap.onSections ((tensorFunctor ℤ APN).map bPN).hom VPN
    (Tilde.const TPN ((1 : APN) ⊗ₜ[ℤ] (1 : MPN)) 1 VPN _) = _
  have hb : bPN (1 : MPN) = (2 : MPN) := by
    change (2 : ℤ) • (1 : APN) = (2 : APN)
    norm_num [zsmul_eq_mul]
  exact (GLCAffineTildeMap.onSections_const ((tensorFunctor ℤ APN).map bPN).hom
    VPN ((1 : APN) ⊗ₜ[ℤ] (1 : MPN)) 1 (fun _ _ => Submonoid.one_mem _)).trans
      (congrArg (numerator TPN VPN)
        ((tensorFunctor_tmul bPN (1 : APN) (1 : MPN)).trans
          (congrArg (fun x : MPN => (1 : APN) ⊗ₜ[ℤ] x) hb)))

end AffinePullbackNaturalSmoke

section AffinePullbackHomSmoke
open CategoryTheory Opposite AlgebraicGeometry ModuleCat
open GLCAffinePullbackHom GLCAffineTildeBaseChangeMap
private abbrev MPBH := ModuleCat.of ℤ (ZMod 2)
private noncomputable abbrev TPBH := GLCAffineLocalizedBaseChange.Over (S := ZMod 2) MPBH

-- The Hom comparison recognizes the canonical map even for a torsion module.
example :
    (compareHom MPBH (tilde TPBH)).symm
        (pullToTensor (S := ZMod 2) MPBH) = 𝟙 _ := by
  apply (compareHom MPBH (tilde TPBH)).injective
  rw [Equiv.apply_symm_apply, compareHom_apply, Category.comp_id]

-- This is not an instance derived from a global rank-one frame.
example : IsIso (pullToTensor (S := ZMod 2) MPBH) := pullToTensor_isIso MPBH

end AffinePullbackHomSmoke

section AffinePushGlobalSmoke
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient GLCAffinePushGlobal
local notation "FPG" => Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))
local notation "SPG" => Spec (CommRingCat.of ℚ)
private abbrev GPG := SheafOfModules.unit (SPG).ringCatSheaf

-- Nonidentity base ring: pushforward keeps the upstairs section 1/2.
example :
    let x : Global ((GLCSchemeModulePullback.push FPG).obj GPG) :=
      StructureSheaf.toOpen ℚ ⊤ (1/2)
    pushGlobal GPG x = StructureSheaf.toOpen ℚ ⊤ (1/2) := rfl

-- On the structure ring, the actual map sends integer 2 to rational 2.
example :
    (FPG).app ⊤ (globalRingMap ℤ 2) = globalRingMap ℚ (2 : ℚ) := by
  exact app_top_const (R := ℤ) (S := ℚ) 2

end AffinePushGlobalSmoke

section AffineTildeHomEquivSmoke
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient GLCAffineTildeHomEquiv GLCSchemeModuleScalar
local notation "XHE" => Spec (CommRingCat.of ℤ)
private abbrev GHE := SheafOfModules.unit (XHE).ringCatSheaf
private noncomputable def constHE : ModuleCat.of ℤ ℤ ⟶ Global GHE :=
  ModuleCat.semilinearMapAddEquiv (globalRingMap ℤ) (ModuleCat.of ℤ ℤ)
    (GHE.val.obj (op ⊤))
    { toFun := fun n => StructureSheaf.toOpen ℤ ⊤ n
      map_add' := fun n m => map_add (StructureSheaf.toOpen ℤ ⊤).hom n m
      map_smul' := fun n m => map_mul (StructureSheaf.toOpen ℤ ⊤).hom n m }

-- A nonidentity target morphism acts on global numerators through the equivalence.
example :
    let E := homEquiv (ModuleCat.of ℤ ℤ) GHE
    let g := scalar (Z := XHE) (StructureSheaf.toOpen ℤ ⊤ 2)
    E (E.symm constHE ≫ g) 3 = StructureSheaf.toOpen ℤ ⊤ 6 := by
  dsimp only
  rw [homEquiv_naturality, Equiv.apply_symm_apply]
  change (scalar (Z := XHE) (StructureSheaf.toOpen ℤ ⊤ 2)).val.app
    (op (⊤ : (XHE).Opens)) (StructureSheaf.toOpen ℤ ⊤ 3) = _
  rw [scalar_app]
  change (StructureSheaf.toOpen ℤ ⊤ 3) * (StructureSheaf.toOpen ℤ ⊤ 2) =
    StructureSheaf.toOpen ℤ ⊤ 6
  rw [← map_mul]
  rfl

end AffineTildeHomEquivSmoke

section AffineTildeFromGlobalSmoke
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient GLCAffineTildeFromGlobal
local notation "XFG" => Spec (CommRingCat.of ℤ)
private abbrev GFG := SheafOfModules.unit (XFG).ringCatSheaf
private noncomputable def twiceFG : ModuleCat.of ℤ ℤ ⟶ Global GFG :=
  ModuleCat.semilinearMapAddEquiv (globalRingMap ℤ) (ModuleCat.of ℤ ℤ)
    (GFG.val.obj (op ⊤))
    { toFun := fun n => StructureSheaf.toOpen ℤ ⊤ (2 * n)
      map_add' := fun n m => by rw [mul_add, map_add]
      map_smul' := fun n m => by
        change StructureSheaf.toOpen ℤ ⊤ (2 * (n * m)) =
          StructureSheaf.toOpen ℤ ⊤ n * StructureSheaf.toOpen ℤ ⊤ (2 * m)
        rw [← map_mul]
        congr 1
        exact (mul_left_comm 2 n m) }

-- The actual morphism induced by doubling sends the global numerator 3 to 6.
example :
    (fromGlobal (G := GFG) twiceFG).val.app (op (⊤ : (XFG).Opens))
      (GLCAffineTildeHomUnique.numerator (ModuleCat.of ℤ ℤ) ⊤ 3) =
        StructureSheaf.toOpen ℤ ⊤ 6 := by
  rw [fromGlobal_numerator]
  rfl

-- It sends 3/2 to 3 on the basic open where 2 is invertible.
example :
    let U := PrimeSpectrum.basicOpen (2 : ℤ)
    (fromGlobal (G := GFG) twiceFG).val.app (op U)
      (Tilde.const (ModuleCat.of ℤ ℤ) 3 2 U (fun _ h => h)) =
        StructureSheaf.toOpen ℤ U 3 := by
  dsimp only
  rw [fromGlobal_fraction (G := GFG) twiceFG _ _ _ le_rfl]
  apply (quotient_eq_iff (G := GFG) twiceFG _ _ _ le_rfl _).2
  change StructureSheaf.toOpen ℤ (PrimeSpectrum.basicOpen (2 : ℤ)) 6 =
    StructureSheaf.toOpen ℤ (PrimeSpectrum.basicOpen (2 : ℤ)) 2 *
      StructureSheaf.toOpen ℤ (PrimeSpectrum.basicOpen (2 : ℤ)) 3
  rw [← map_mul]
  rfl

end AffineTildeFromGlobalSmoke

section AffineTildeSMulSmoke
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient GLCAffineTildeQuotientGluing GLCAffineTildeQuotientAdd
open GLCAffineTildeQuotientSMul
local notation "XSM" => Spec (CommRingCat.of ℤ)
private abbrev GSM := SheafOfModules.unit (XSM).ringCatSheaf
private noncomputable def constSM : ModuleCat.of ℤ ℤ ⟶ Global GSM :=
  ModuleCat.semilinearMapAddEquiv (globalRingMap ℤ) (ModuleCat.of ℤ ℤ)
    (GSM.val.obj (op ⊤))
    { toFun := fun n => StructureSheaf.toOpen ℤ ⊤ n
      map_add' := fun n m => map_add (StructureSheaf.toOpen ℤ ⊤).hom n m
      map_smul' := fun n m => map_mul (StructureSheaf.toOpen ℤ ⊤).hom n m }

-- Multiplication by the actual scalar section 2/3 sends 3/5 to 2/5.
example :
    let U := PrimeSpectrum.basicOpen (3 : ℤ) ⊓ PrimeSpectrum.basicOpen (5 : ℤ)
    let he : U ≤ PrimeSpectrum.basicOpen (3 : ℤ) := inf_le_left
    let hd : U ≤ PrimeSpectrum.basicOpen (5 : ℤ) := inf_le_right
    onSections (G := GSM) constSM (StructureSheaf.const ℤ 2 3 U (fun _ h => he h) •
      sectionFraction U (M := ModuleCat.of ℤ ℤ) 3 5 hd) =
      StructureSheaf.const ℤ 2 5 U (fun _ h => hd h) := by
  dsimp only
  rw [onSections_smul]
  unfold sectionFraction
  rw [onSections_const, ← quotient_smul_fraction]
  apply (quotient_eq_iff (G := GSM) constSM _ _ _ _ _).2
  change StructureSheaf.toOpen ℤ (PrimeSpectrum.basicOpen (3 : ℤ) ⊓ PrimeSpectrum.basicOpen (5 : ℤ)) 6 =
    StructureSheaf.toOpen ℤ _ 15 * StructureSheaf.const ℤ 2 5
      (PrimeSpectrum.basicOpen (3 : ℤ) ⊓ PrimeSpectrum.basicOpen (5 : ℤ)) (fun _ h => h.2)
  rw [StructureSheaf.toOpen_eq_const, StructureSheaf.toOpen_eq_const, StructureSheaf.const_mul]
  apply StructureSheaf.const_ext
  decide

end AffineTildeSMulSmoke

section AffineTildeAddSmoke
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient GLCAffineTildeQuotientGluing GLCAffineTildeQuotientAdd
local notation "XAD" => Spec (CommRingCat.of ℤ)
private abbrev GAD := SheafOfModules.unit (XAD).ringCatSheaf
private noncomputable def constAD : ModuleCat.of ℤ ℤ ⟶ Global GAD :=
  ModuleCat.semilinearMapAddEquiv (globalRingMap ℤ) (ModuleCat.of ℤ ℤ)
    (GAD.val.obj (op ⊤))
    { toFun := fun n => StructureSheaf.toOpen ℤ ⊤ n
      map_add' := fun n m => map_add (StructureSheaf.toOpen ℤ ⊤).hom n m
      map_smul' := fun n m => map_mul (StructureSheaf.toOpen ℤ ⊤).hom n m }

-- On the open where both denominators are units, the glued image of 1/2 + 1/3 is 5/6.
example :
    let U := PrimeSpectrum.basicOpen (2 : ℤ) ⊓ PrimeSpectrum.basicOpen (3 : ℤ)
    let M := ModuleCat.of ℤ ℤ
    let hd : U ≤ PrimeSpectrum.basicOpen (2 : ℤ) := inf_le_left
    let he : U ≤ PrimeSpectrum.basicOpen (3 : ℤ) := inf_le_right
    onSections (G := GAD) constAD
      (Tilde.const M 1 2 U (fun _ h => hd h) + Tilde.const M 1 3 U (fun _ h => he h)) =
      StructureSheaf.const ℤ 5 6 U (fun _ h => denom_mul hd he h) := by
  dsimp only
  rw [onSections_add, onSections_const, onSections_const, ← quotient_add]
  apply (quotient_eq_iff (G := GAD) constAD _ _ _ _ _).2
  change (Spec.structureSheaf ℤ).val.map (homOfLE le_top).op
      (StructureSheaf.toOpen ℤ ⊤ 5) =
    (StructureSheaf.toOpen ℤ _ 6) * StructureSheaf.const ℤ 5 6
      (PrimeSpectrum.basicOpen (2 : ℤ) ⊓ PrimeSpectrum.basicOpen (3 : ℤ))
      (fun _ h => denom_mul inf_le_left inf_le_right h)
  change StructureSheaf.toOpen ℤ (PrimeSpectrum.basicOpen (2 : ℤ) ⊓ PrimeSpectrum.basicOpen (3 : ℤ)) 5 = _
  rw [StructureSheaf.toOpen_eq_const, StructureSheaf.toOpen_eq_const, StructureSheaf.const_mul]
  apply StructureSheaf.const_ext
  decide

end AffineTildeAddSmoke

section AffineTildeGluingSmoke
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient GLCAffineTildeQuotientGluing
local notation "XGL" => Spec (CommRingCat.of ℤ)
private abbrev GGL := SheafOfModules.unit (XGL).ringCatSheaf

private noncomputable def constGL : ModuleCat.of ℤ ℤ ⟶ Global GGL :=
  ModuleCat.semilinearMapAddEquiv (globalRingMap ℤ) (ModuleCat.of ℤ ℤ)
    (GGL.val.obj (op ⊤))
    { toFun := fun n => StructureSheaf.toOpen ℤ ⊤ n
      map_add' := fun n m => map_add (StructureSheaf.toOpen ℤ ⊤).hom n m
      map_smul' := fun n m => map_mul (StructureSheaf.toOpen ℤ ⊤).hom n m }

-- The glued image of 1/2 on D(2) restricts to the structure-sheaf fraction on D(2) ∩ D(3).
example :
    let U := PrimeSpectrum.basicOpen (2 : ℤ)
    let V := U ⊓ PrimeSpectrum.basicOpen (3 : ℤ)
    let i : V ⟶ U := homOfLE inf_le_left
    (GGL.val.map i.op) (onSections (G := GGL) constGL
      (Tilde.const (ModuleCat.of ℤ ℤ) 1 2 U (fun _ h => h))) =
      StructureSheaf.const ℤ 1 2 V (fun _ h => h.1) := by
  dsimp only
  rw [onSections_res, Tilde.res_const, onSections_const]
  all_goals try exact inf_le_left
  apply (quotient_eq_iff (G := GGL) constGL _ _ _ _ _).2
  change (Spec.structureSheaf ℤ).val.map (homOfLE le_top).op
      (StructureSheaf.toOpen ℤ ⊤ 1) =
    (StructureSheaf.toOpen ℤ _ 2) * StructureSheaf.const ℤ 1 2
      (PrimeSpectrum.basicOpen (2 : ℤ) ⊓ PrimeSpectrum.basicOpen (3 : ℤ)) (fun _ h => h.1)
  rw [map_one, map_one, StructureSheaf.toOpen_eq_const, StructureSheaf.const_mul_rev]

end AffineTildeGluingSmoke

section AffineTildeOverlapSmoke
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient GLCAffineTildeQuotientOverlap
local notation "XOT" => Spec (CommRingCat.of ℤ)
local notation "MOT" => ModuleCat.of ℤ (ℤ × ZMod 2)

-- The two numerators are different globally, but 2 kills their difference.
example : ((3, 1) : ℤ × ZMod 2) ≠ (3, 0) := by
  intro h
  have e := congrArg Prod.snd h
  exact one_ne_zero e

example {G : (XOT).Modules} (a : MOT ⟶ Global G) :
    let U := PrimeSpectrum.basicOpen (2 : ℤ)
    let hd : U ≤ PrimeSpectrum.basicOpen (1 : ℤ) := fun p _ => Submonoid.one_mem p.asIdeal.primeCompl
    quotient (G := G) a U (3, 1) 1 hd = quotient (G := G) a U (3, 0) 1 hd := by
  dsimp only
  apply quotient_eq_of_fibers
  intro p
  apply LocalizedModule.mk_eq.mpr
  refine ⟨⟨2, p.2⟩, ?_⟩
  change (2 : ℤ) • (1 : ℤ) • ((3, 1) : ℤ × ZMod 2) =
    (2 : ℤ) • (1 : ℤ) • ((3, 0) : ℤ × ZMod 2)
  simp only [one_smul]
  ext
  · rfl
  · change (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2)
    decide

end AffineTildeOverlapSmoke

section AffineLocalQuotientSmoke
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient
local notation "XZ" => Spec (CommRingCat.of ℤ)
private abbrev GZ := SheafOfModules.unit (XZ).ringCatSheaf

private noncomputable def constZ : ModuleCat.of ℤ ℤ ⟶ Global GZ :=
  ModuleCat.semilinearMapAddEquiv (globalRingMap ℤ) (ModuleCat.of ℤ ℤ)
    (GZ.val.obj (op ⊤))
    { toFun := fun n => StructureSheaf.toOpen ℤ ⊤ n
      map_add' := fun n m => map_add (StructureSheaf.toOpen ℤ ⊤).hom n m
      map_smul' := fun n m => map_mul (StructureSheaf.toOpen ℤ ⊤).hom n m }

/-- The quotient of 1 by the nonunit 2 on D(2) is the actual structure-sheaf fraction. -/
example :
    quotient (G := GZ) constZ (PrimeSpectrum.basicOpen (2 : ℤ)) 1 2 le_rfl =
      StructureSheaf.const ℤ 1 2 (PrimeSpectrum.basicOpen (2 : ℤ)) (fun _ => id) := by
  apply (quotient_eq_iff (G := GZ) constZ _ _ _ le_rfl _).2
  change (Spec.structureSheaf ℤ).val.map (homOfLE le_top).op
      (StructureSheaf.toOpen ℤ ⊤ 1) =
    (StructureSheaf.toOpen ℤ (PrimeSpectrum.basicOpen (2 : ℤ)) 2) *
      StructureSheaf.const ℤ 1 2 (PrimeSpectrum.basicOpen (2 : ℤ)) (fun _ => id)
  rw [map_one, map_one, StructureSheaf.toOpen_eq_const, StructureSheaf.const_mul_rev]

end AffineLocalQuotientSmoke

section AffineTildeHomUniqueSmoke
open CategoryTheory Opposite AlgebraicGeometry ModuleCat
open GLCAffineTildeHomUnique GLCAffineTildeFunctor

-- The square of the actual coordinate swap is the identity, checked by global numerators.
example :
    let V := ModuleCat.of ℚ (ℚ × ℚ)
    let e : V ≃ₗ[ℚ] V := LinearEquiv.prodComm ℚ ℚ ℚ
    (sheafIso e).hom ≫ (sheafIso e).hom = 𝟙 (tilde V) := by
  dsimp only
  apply hom_ext_of_numerator
  intro m
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
    SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.comp_apply, ModuleCat.id_apply]
  unfold numerator
  rw [sheafIso_const, sheafIso_const]
  rfl

end AffineTildeHomUniqueSmoke

section AffineStalkTensorSmoke
open AlgebraicGeometry ModuleCat TensorProduct GLCAffineLocalizedBaseChange GLCAffineStalkTensor
local notation "V" => ModuleCat.of ℤ (ℤ × ℤ)

-- The algebraic comparison for the localized two-coordinate module.
example :
    let p : PrimeSpectrum ℚ := ⟨⊥, Ideal.bot_prime⟩
    letI : p.asIdeal.IsPrime := p.isPrime
    let d : (Base (R := ℤ) p).asIdeal.primeCompl := ⟨2, by
      change (algebraMap ℤ ℚ (2 : ℤ)) ∉ (⊥ : Ideal ℚ)
      norm_num⟩
    let d' : p.asIdeal.primeCompl := ⟨2, by
      change (2 : ℚ) ∉ (⊥ : Ideal ℚ)
      norm_num⟩
    stalkTensor V p (unitTensor V p (LocalizedModule.mk ((3, -1) : ℤ × ℤ) d)) =
      LocalizedModule.mk ((1 : ℚ) ⊗ₜ[ℤ] ((3, -1) : ℤ × ℤ)) d' := by
  dsimp only
  rw [stalkTensor_one, atPrime_fraction]
  congr 1

end AffineStalkTensorSmoke

section AffineTildeBaseChangeAgreementSmoke
open AlgebraicGeometry ModuleCat TensorProduct GLCSchemeModulePullback
open GLCAffineTildeBaseChangeMap GLCAffineTildeBaseChangeAgreement

local notation "Pol" => Polynomial ℚ
local notation "A" => ModuleCat.of ℚ ℚ

-- The canonical map is invertible for the negative frame over Q → Q[X].
example : IsIso (pullToTensor (S := Pol) A) :=
  pullToTensor_isIso_of_frame (LinearEquiv.neg ℚ : A ≃ₗ[ℚ] A)

end AffineTildeBaseChangeAgreementSmoke

section AffineTildeBaseChangeMapSmoke
open Opposite AlgebraicGeometry ModuleCat TensorProduct GLCSchemeModulePullback
open GLCAffineTildeBaseChangeMap

local notation "V" => ModuleCat.of ℤ (ℤ × ℤ)

-- On D(2), the transpose preserves the actual two-coordinate fraction.
example :
    let f := Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))
    let U := PrimeSpectrum.basicOpen (2 : ℤ)
    let h : ∀ p ∈ U, (2 : ℤ) ∈ (p : PrimeSpectrum.Top ℤ).asIdeal.primeCompl := fun _ hp => hp
    let h' : ∀ p ∈ f ⁻¹ᵁ U, (2 : ℚ) ∈ (p : PrimeSpectrum.Top ℚ).asIdeal.primeCompl :=
      fun _ hp => hp
    ((SheafOfModules.pullbackPushforwardAdjunction (ringMap f)).homEquiv _ _
      (pullToTensor V)).val.app (op U) (Tilde.const V (3, -1) 2 U h) =
      Tilde.const (GLCAffineLocalizedBaseChange.Over (S := ℚ) V)
        ((1 : ℚ) ⊗ₜ[ℤ] ((3, -1) : ℤ × ℤ)) 2 (f ⁻¹ᵁ U) h' := by
  dsimp only
  rw [pullToTensor_transpose]
  exact toPush_fraction V _ _ _ _

end AffineTildeBaseChangeMapSmoke

section AffineLocalizedBaseChangeSmoke
open AlgebraicGeometry ModuleCat TensorProduct GLCAffineLocalizedBaseChange

local notation "V" => ModuleCat.of ℤ (ℤ × ℤ)

-- Two independent coordinates and a nonunit denominator downstairs.
example :
    let p : PrimeSpectrum ℚ := ⟨⊥, Ideal.bot_prime⟩
    letI : p.asIdeal.IsPrime := p.isPrime
    let d : (Base (R := ℤ) p).asIdeal.primeCompl := ⟨2, by
      change (algebraMap ℤ ℚ (2 : ℤ)) ∉ (⊥ : Ideal ℚ)
      norm_num⟩
    let d' : p.asIdeal.primeCompl := ⟨2, by
      change (2 : ℚ) ∉ (⊥ : Ideal ℚ)
      norm_num⟩
    atPrime V p (LocalizedModule.mk ((3, -1) : ℤ × ℤ) d) =
      LocalizedModule.mk ((1 : ℚ) ⊗ₜ[ℤ] ((3, -1) : ℤ × ℤ)) d' := by
  dsimp only
  rw [atPrime_fraction]
  congr 1

end AffineLocalizedBaseChangeSmoke

section AffineFramedBaseChangeSmoke
open Opposite AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffineFramedBaseChange

local notation "S" => Polynomial ℚ
local notation "A" => ModuleCat.of ℚ ℚ
local notation "T" => ModuleCat.of S (S ⊗[ℚ] ℚ)

-- Over Q → Q[X], the tensor fraction (2⊗3)/X has coordinate −6/X
-- in the pulled negative frame, via the actual comparison.
example :
    let f := Spec.map (CommRingCat.ofHom (algebraMap ℚ S))
    let e : A ≃ₗ[ℚ] A := LinearEquiv.neg ℚ
    let x : S := Polynomial.X
    let U := PrimeSpectrum.basicOpen x
    let h : ∀ p ∈ U, x ∈ (p : PrimeSpectrum.Top S).asIdeal.primeCompl := fun _ hx => hx
    ((baseChange e).inv ≫ (pullFrame e f).hom).val.app (op U)
      (Tilde.const T ((2 : S) ⊗ₜ[ℚ] (3 : ℚ)) x U h) =
      StructureSheaf.const S (-6 : S) x U h := by
  dsimp only
  rw [baseChange_inv_fraction]
  congr 1
  change algebraMap ℚ S (-3 : ℚ) * 2 = (-6 : S)
  have h := congrArg (algebraMap ℚ S) (show (-3 : ℚ) * 2 = -6 by norm_num)
  simpa using h

end AffineFramedBaseChangeSmoke

section SchemeFrameChangeSmoke
open Opposite AlgebraicGeometry ModuleCat GLCSchemeModulePullback

local notation "R" => ℚ × ℚ
local notation "A" => ModuleCat.of R R
local notation "B" => CommRingCat.of R

-- The actual transition between pulled frames sends 1 to the swapped unit (3,2).
example :
    let u : Rˣ := ⟨(2, 3), (1 / 2, 1 / 3), by ext <;> norm_num, by ext <;> norm_num⟩
    let e₁ : A ≃ₗ[R] A := LinearEquiv.refl R R
    let e₂ : A ≃ₗ[R] A := LinearEquiv.smulOfUnit u
    let g : B ⟶ B := CommRingCat.ofHom ((RingEquiv.prodComm : R ≃+* R).toRingHom)
    let f := Spec.map g
    (Scheme.ΓSpecIso B).hom
      (((pullFrame e₁ f).inv ≫ (pullFrame e₂ f).hom).val.app
        (op (⊤ : (Spec B).Opens)) (1 : Γ(Spec B, ⊤))) = (3, 2) := by
  dsimp only
  rw [GLCSchemeFrameChange.pullFrame_transition, GLCSchemeModuleScalar.scalar_atOne]
  refine (CategoryTheory.congr_fun (Scheme.ΓSpecIso B).inv_hom_id _).trans ?_
  change ((3 : ℚ) * 1, (2 : ℚ) * 1) = (3, 2)
  simp

end SchemeFrameChangeSmoke

section SchemeModuleScalarSmoke
open Opposite AlgebraicGeometry GLCSchemeModulePullback GLCSchemeModuleScalar

local notation "R" => Polynomial ℚ

-- Conjugating the pullback of multiplication by X gives X², evaluated on 1.
example :
    let g : CommRingCat.of R ⟶ CommRingCat.of R :=
      CommRingCat.ofHom (Polynomial.compRingHom ((Polynomial.X : R) ^ 2))
    let f := Spec.map g
    let i := pullUnitIso f
    let r := (Scheme.ΓSpecIso (CommRingCat.of R)).inv (Polynomial.X : R)
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom
      ((i.inv ≫ (pull f).map (GLCSchemeModuleScalar.scalar r) ≫ i.hom).val.app
        (op (⊤ : (Spec (CommRingCat.of R)).Opens)) (1 : Γ(Spec (CommRingCat.of R), ⊤))) = (Polynomial.X : R) ^ 2 := by
  dsimp only
  rw [GLCSchemeModuleScalar.pullUnitIso_specScalar, Iso.inv_hom_id_assoc,
    GLCSchemeModuleScalar.scalar_atOne]
  simp [Polynomial.compRingHom]

end SchemeModuleScalarSmoke

section SchemeModulePullbackSmoke
open Opposite AlgebraicGeometry

local notation "R" => Polynomial ℚ
local notation "x" => (Polynomial.X : R)

-- The actual structure-sheaf map for X ↦ X² sends the fraction 1/X to 1/X².
example :
    let g : CommRingCat.of R ⟶ CommRingCat.of R :=
      CommRingCat.ofHom (Polynomial.compRingHom (x ^ 2))
    let U := PrimeSpectrum.basicOpen x
    let V := Spec.map g ⁻¹ᵁ U
    let h : ∀ p ∈ U, x ∈ (p : PrimeSpectrum.Top R).asIdeal.primeCompl := fun _ hx => hx
    let hV : ∀ p ∈ V, x ^ 2 ∈ (p : PrimeSpectrum.Top R).asIdeal.primeCompl := by
      intro p hp
      have hx := h (PrimeSpectrum.comap g.hom p) hp
      change g.hom x ∉ p.asIdeal at hx
      change x ^ 2 ∉ p.asIdeal
      simpa [g, Polynomial.compRingHom] using hx
    ((SheafOfModules.pullbackPushforwardAdjunction
      (GLCSchemeModulePullback.ringMap (Spec.map g))).homEquiv _ _
        (GLCSchemeModulePullback.pullUnitIso (Spec.map g)).hom).val.app (op U)
      (StructureSheaf.const R 1 x U h) = StructureSheaf.const R 1 (x ^ 2) V hV := by
  dsimp only
  rw [GLCSchemeModulePullback.pullUnitIso_transpose, GLCSchemeModulePullback.toPushUnit_specFraction]
  simp [Polynomial.compRingHom]

end SchemeModulePullbackSmoke

section TildeUnitSmoke
open Opposite AlgebraicGeometry ModuleCat

local notation "R" => Polynomial ℚ
local notation "L" => ModuleCat.of R R
local notation "X" => (Polynomial.X : R)

-- A nontrivial frame changes the numerator on D(X) in the actual structure sheaf.
example :
    let U := PrimeSpectrum.basicOpen X
    let h : ∀ x ∈ U, X ∈ (x : PrimeSpectrum.Top R).asIdeal.primeCompl := fun _ hx => hx
    (GLCAffineTildeUnit.frameIso (LinearEquiv.neg R : L ≃ₗ[R] L)).hom.val.app (op U)
      (Tilde.const L (1 : R) X U h) = StructureSheaf.const R (-1 : R) X U h := by
  dsimp only
  rw [GLCAffineTildeUnit.frameIso_fraction]
  rfl

end TildeUnitSmoke

section TildeFunctorSmoke
open Opposite AlgebraicGeometry ModuleCat GLCAffineTildeFunctor

local notation "R" => Polynomial ℚ
local notation "L" => ModuleCat.of R R
local notation "X" => (Polynomial.X : R)

-- The actual sheaf isomorphism for the negated frame carries a fraction
-- with a nonunit denominator to the fraction with its numerator negated.
example :
    let U := PrimeSpectrum.basicOpen X
    let h : ∀ x ∈ U, X ∈ (x : PrimeSpectrum.Top R).asIdeal.primeCompl := fun _ hx => hx
    (sheafIso (LinearEquiv.neg R : L ≃ₗ[R] L)).hom.val.app (op U)
      (Tilde.const L (1 : R) X U h) = Tilde.const L (-1 : R) X U h := by
  dsimp only
  rw [sheafIso_const]
  rfl

end TildeFunctorSmoke

section TildeSheafMapSmoke
open Opposite AlgebraicGeometry ModuleCat GLCAffineTildeSheafMap

local notation "R" => Polynomial ℚ
local notation "L" => ModuleCat.of R R
local notation "X" => (Polynomial.X : R)

-- The actual O-module morphism sends 1/X to -1/X on D(X).
example :
    let U := PrimeSpectrum.basicOpen X
    let h : ∀ x ∈ U, X ∈ (x : PrimeSpectrum.Top R).asIdeal.primeCompl :=
      fun _ hx => hx
    (sheafMap (-(LinearMap.id : L →ₗ[R] L))).val.app (op U) (Tilde.const L (1 : R) X U h) =
      Tilde.const L (-1 : R) X U h := by
  dsimp only
  rw [sheafMap_app, GLCAffineTildeMap.onSections_const]
  rfl

end TildeSheafMapSmoke

section TildeMapSmoke
open Opposite AlgebraicGeometry ModuleCat GLCAffineTildeMap

local notation "R" => Polynomial ℚ
local notation "L" => ModuleCat.of R R
local notation "X" => (Polynomial.X : R)

-- Negation preserves the actual denominator X in sections over D(X).
example :
    let U := PrimeSpectrum.basicOpen X
    let h : ∀ x ∈ U, X ∈ (x : PrimeSpectrum.Top R).asIdeal.primeCompl :=
      fun _ hx => hx
    onSections (-(LinearMap.id : L →ₗ[R] L)) U (Tilde.const L (1 : R) X U h) =
      Tilde.const L (-1 : R) X U h := by
  dsimp only
  rw [onSections_const]
  rfl

example : ¬IsUnit X := Polynomial.not_isUnit_X

end TildeMapSmoke

section UnitCocycleSmoke
open TensorProduct GLCRankOneUnitCocycle

local notation "B" => ℚ × ℚ
local notation "C" => (B ⊗[ℚ] B)

private def unequalFrame : Bˣ :=
  ⟨(2, 3), (1 / 2, 1 / 3), by ext <;> norm_num, by ext <;> norm_num⟩

private noncomputable def frameCocycle (w : Bˣ) : Cocycle ℚ B where
  coeff :=
    ⟨(↑w⁻¹ : B) ⊗ₜ[ℚ] (w : B), (w : B) ⊗ₜ[ℚ] (↑w⁻¹ : B),
      by rw [Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, Units.mul_inv]; rfl,
      by rw [Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, Units.inv_mul]; rfl⟩
  normalized := by
    change diagonal ℚ B ((↑w⁻¹ : B) ⊗ₜ[ℚ] (w : B)) = 1
    rw [diagonal_tmul, Units.inv_mul]
  cocycle := by
    change face12 ℚ B ((↑w⁻¹ : B) ⊗ₜ[ℚ] (w : B)) *
      face23 ℚ B ((↑w⁻¹ : B) ⊗ₜ[ℚ] (w : B)) =
      face13 ℚ B ((↑w⁻¹ : B) ⊗ₜ[ℚ] (w : B))
    rw [face12_tmul, face23_tmul, face13_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, Units.mul_inv, one_mul]

private noncomputable def mixedPoint : C →ₐ[ℚ] ℚ :=
  Algebra.TensorProduct.lift (AlgHom.fst ℚ ℚ ℚ) (AlgHom.snd ℚ ℚ ℚ)
    (fun _ _ => mul_comm _ _)

-- A mixed overlap point sees 3/2, not 1 or the inverse transition 2/3.
example : mixedPoint ((datum ℚ B (frameCocycle unequalFrame)).rho 1) = 3 / 2 := by
  rw [datum_rho_one]
  change mixedPoint (((1 / 2, 1 / 3) : B) ⊗ₜ[ℚ] ((2, 3) : B)) = _
  rw [mixedPoint, Algebra.TensorProduct.lift_tmul]
  norm_num

example : mixedPoint ((datum ℚ B (inverse ℚ B (frameCocycle unequalFrame))).rho 1) = 2 / 3 := by
  rw [datum_rho_one]
  change mixedPoint (((2, 3) : B) ⊗ₜ[ℚ] ((1 / 2, 1 / 3) : B)) = _
  rw [mixedPoint, Algebra.TensorProduct.lift_tmul]
  norm_num

example : (datum ℚ B (frameCocycle unequalFrame)).rho (unequalFrame : B) =
    (1 : B) ⊗ₜ[ℚ] (unequalFrame : B) := by
  rw [datum_rho]
  change ((unequalFrame : B) ⊗ₜ[ℚ] (1 : B)) *
    ((↑unequalFrame⁻¹ : B) ⊗ₜ[ℚ] (unequalFrame : B)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, one_mul]

open GLCRankOneFrameChange

private theorem unequalCompatible :
    Compatible ℚ B (frameCocycle 1) (frameCocycle unequalFrame) (unequalFrame : B) := by
  change ((unequalFrame : B) ⊗ₜ[ℚ] (1 : B)) *
    ((↑unequalFrame⁻¹ : B) ⊗ₜ[ℚ] (unequalFrame : B)) =
    ((1 : B) ⊗ₜ[ℚ] (unequalFrame : B)) * (1 : C)
  rw [Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, one_mul, mul_one]

private noncomputable def trivialGenerator :
    GLCAmitsurCoaction.invariants ℚ B B (datum ℚ B (frameCocycle 1)) :=
  ⟨1, by
    change (datum ℚ B (frameCocycle 1)).rho 1 = (1 : B) ⊗ₜ[ℚ] (1 : B)
    rw [datum_rho_one]
    rfl⟩

-- An actual map on the invariant submodules sends 1 to the two unequal coordinates.
example : (invariantEquiv ℚ B (frameCocycle 1) (frameCocycle unequalFrame)
    unequalFrame unequalCompatible trivialGenerator).val = ((2, 3) : B) := by
  rw [invariantEquiv_val]
  change (1 : B) * (unequalFrame : B) = _
  rw [one_mul]
  rfl

example :
    let e := invariantEquiv ℚ B (frameCocycle 1) (frameCocycle unequalFrame)
      unequalFrame unequalCompatible
    (e.symm (e trivialGenerator)).val = (1 : B) := by
  dsimp only
  rw [LinearEquiv.symm_apply_apply]
  rfl

open GLCRankOneGauge

private def secondFrame : Bˣ :=
  ⟨(5, 2), (1 / 5, 1 / 2), by ext <;> norm_num, by ext <;> norm_num⟩

-- Two unequal frame changes give ratio 6/10 at the mixed overlap point.
example :
    mixedPoint ((reframe ℚ B (reframe ℚ B (frameCocycle 1) unequalFrame) secondFrame).coeff :
      C) = 3 / 5 := by
  rw [← reframe_mul, reframe_coeff]
  change mixedPoint ((((1 / 5, 1 / 2) : B) * ((1 / 2, 1 / 3) : B)) ⊗ₜ[ℚ]
    (((2, 3) : B) * ((5, 2) : B)) * (1 : C)) = _
  rw [mul_one, mixedPoint, Algebra.TensorProduct.lift_tmul]
  norm_num

-- The sequentially changed invariant generator is (10, 6), not a base scalar.
example :
    (reframeIso ℚ B (reframe ℚ B (frameCocycle 1) unequalFrame) secondFrame
      (reframeIso ℚ B (frameCocycle 1) unequalFrame trivialGenerator)).val = ((10, 6) : B) := by
  rw [reframeIso_mul_val, reframeIso_val]
  change (1 : B) * (((2, 3) : B) * ((5, 2) : B)) = _
  rw [one_mul]
  ext <;> norm_num

open GLCRankOneIso GLCRankOneGauge in
-- Reading off an isomorphism from the unequal frame recovers both unit coordinates.
example :
    unitOfIso ℚ B (frameCocycle 1) (reframe ℚ B (frameCocycle 1) unequalFrame)
      (reframeIso ℚ B (frameCocycle 1) unequalFrame) = unequalFrame := by
  apply Units.ext
  rw [unitOfIso_val]
  exact GLCRankOneHom.scalar_invariantMap ℚ B _ _ _ (reframe_compatible ℚ B _ _)

open GLCRankOneFramedObject

private noncomputable def twistedBaseFrame : (B ⊗[ℚ] ℚ) ≃ₗ[B] B :=
  (AlgebraTensorModule.rid ℚ B B).trans (LinearEquiv.smulOfUnit unequalFrame)

private theorem twistedBaseFrame_one :
    twistedBaseFrame ((1 : B) ⊗ₜ[ℚ] (1 : ℚ)) = (unequalFrame : B) := by
  change (unequalFrame : B) * ((1 : ℚ) • (1 : B)) = _
  rw [one_smul, mul_one]

example : (baseRecovery ℚ B ℚ twistedBaseFrame 1).val = ((2, 3) : B) := by
  rw [baseRecovery_val, twistedBaseFrame_one]
  rfl

-- The cocycle comes from a base module and its chosen frame, not from a
-- pre-specified transition. Evaluation at the mixed point detects the twist.
example : mixedPoint ((framedCocycle ℚ B ℚ twistedBaseFrame).coeff : C) = 3 / 2 := by
  have h : twistedBaseFrame ((↑unequalFrame⁻¹ : B) ⊗ₜ[ℚ] (1 : ℚ)) = 1 := by
    change (unequalFrame : B) * ((1 : ℚ) • (↑unequalFrame⁻¹ : B)) = 1
    rw [one_smul, Units.mul_inv]
  rw [← datum_rho_one, ← h, framedCocycle_rho_tmul, twistedBaseFrame_one]
  change mixedPoint (((1 / 2, 1 / 3) : B) ⊗ₜ[ℚ] ((2, 3) : B)) = _
  rw [mixedPoint, Algebra.TensorProduct.lift_tmul]
  norm_num

open GLCRankOneTensor in
-- The isomorphism of actual base modules multiplies two unequal invariant generators.
example :
    let U := reframe ℚ B (frameCocycle 1) unequalFrame
    let V := reframe ℚ B (frameCocycle 1) secondFrame
    (tensorIso ℚ B U V
      (reframeIso ℚ B (frameCocycle 1) unequalFrame trivialGenerator ⊗ₜ[ℚ]
        reframeIso ℚ B (frameCocycle 1) secondFrame trivialGenerator)).val = ((10, 6) : B) := by
  dsimp only
  rw [tensorIso_tmul, invariantProduct_val, reframeIso_val, reframeIso_val]
  change (((1 : B) * (2, 3)) * ((1 : B) * (5, 2))) = _
  rw [one_mul, one_mul]
  ext <;> norm_num

end UnitCocycleSmoke

section InvariantPairingSmoke
open TensorProduct GLCRankOneInvariantPairing

local notation "B" => ℚ × ℚ

private def chartUnit : Bˣ :=
  ⟨(2, 3), (1 / 2, 1 / 3), by ext <;> norm_num, by ext <;> norm_num⟩

private noncomputable def twistMap (w : Bˣ) : B →ₗ[B] B ⊗[ℚ] B where
  toFun b := (b * (↑w⁻¹ : B)) ⊗ₜ[ℚ] (w : B)
  map_add' := by
    intro b c
    rw [add_mul, TensorProduct.add_tmul]
  map_smul' := by
    intro b c
    change (((b * c) * (↑w⁻¹ : B)) ⊗ₜ[ℚ] (w : B)) =
      b • ((c * (↑w⁻¹ : B)) ⊗ₜ[ℚ] (w : B))
    exact (congrArg (fun z : B => z ⊗ₜ[ℚ] (w : B)) (mul_assoc b c (↑w⁻¹ : B))).trans
      (TensorProduct.smul_tmul' b (c * (↑w⁻¹ : B)) (w : B))

private theorem twistMap_apply (w : Bˣ) (b : B) :
    twistMap w b = (b * (↑w⁻¹ : B)) ⊗ₜ[ℚ] (w : B) := rfl

private noncomputable def twist (w : Bˣ) : GLCAmitsurCoaction.Datum ℚ B B where
  rho := twistMap w
  counit_rho b := by
    rw [twistMap_apply, GLCAmitsurCoaction.counit_tmul, smul_eq_mul, mul_assoc, Units.inv_mul, mul_one]
  coassoc b := by
    simp only [twistMap_apply, AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply,
      GLCAmitsurModule.unit_apply, Units.mul_inv]

private theorem twists_inverse (w : Bˣ) :
    (twist w).rho 1 * (twist w⁻¹).rho 1 = (1 : B ⊗[ℚ] B) := by
  change (((1 : B) * (↑w⁻¹ : B)) ⊗ₜ[ℚ] (w : B)) *
    (((1 : B) * (↑(w⁻¹)⁻¹ : B)) ⊗ₜ[ℚ] (↑w⁻¹ : B)) = _
  rw [one_mul, one_mul, inv_inv, Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, Units.mul_inv]
  rfl

private noncomputable def twistGenerator (w : Bˣ) :
    GLCAmitsurCoaction.invariants ℚ B B (twist w) :=
  ⟨w, by
    change (((w : B) * (↑w⁻¹ : B)) ⊗ₜ[ℚ] (w : B)) = (1 : B) ⊗ₜ[ℚ] (w : B)
    rw [Units.mul_inv]⟩

-- Each invariant generator has unequal coordinates, but their product descends to 1.
example :
    ∃! a : ℚ, algebraMap ℚ B a =
      (twistGenerator chartUnit).val * (twistGenerator chartUnit⁻¹).val :=
  existsUnique_product ℚ B (twist chartUnit) (twist chartUnit⁻¹) (twists_inverse chartUnit)
    (twistGenerator chartUnit) (twistGenerator chartUnit⁻¹)

example :
    (twistGenerator chartUnit).val * (twistGenerator chartUnit⁻¹).val = (1 : B) :=
  Units.mul_inv chartUnit


example : ¬∃ a : ℚ, algebraMap ℚ B a = (twistGenerator chartUnit).val := by
  rintro ⟨a, ha⟩
  have h₁ := congrArg Prod.fst ha
  have h₂ := congrArg Prod.snd ha
  change a = 2 at h₁
  change a = 3 at h₂
  linarith

-- Start from the independently defined twisted coaction, not from datum.
open GLCRankOneUnitCocycle in
example : mixedPoint ↑((ofDatum ℚ B (twist chartUnit)).coeff⁻¹) = 2 / 3 := by
  rw [ofDatum_inverse_coefficient]
  change mixedPoint (Algebra.TensorProduct.comm ℚ B B (twistMap chartUnit 1)) = _
  rw [twistMap_apply, one_mul, Algebra.TensorProduct.comm_tmul]
  change mixedPoint (((2, 3) : B) ⊗ₜ[ℚ] ((1 / 2, 1 / 3) : B)) = _
  rw [mixedPoint, Algebra.TensorProduct.lift_tmul]
  norm_num

open GLCRankOneUnitCocycle in
example : datum ℚ B (ofDatum ℚ B (twist chartUnit)) = twist chartUnit :=
  datum_ofDatum ℚ B _

end InvariantPairingSmoke

section RankOneOpenSmoke
open TensorProduct GLCRankOneOpen

local notation "R" => Polynomial ℚ

-- The function defining the open is genuinely not a unit on the base.
example : ¬IsUnit (Polynomial.X : R) := Polynomial.not_isUnit_X

-- Over D(X) the chart is multiplication by the now-invertible X.
example :
    let f := TensorProduct.lid R R
    let X : R := Polynomial.X
    let C := Localization.Away (f ((1 : R) ⊗ₜ[R] X))
    chartAway R R R f 1 X ((1 : C) ⊗ₜ[R] (1 : R)) = algebraMap R C X := by
  dsimp only
  rw [chartAway_tmul, one_mul, TensorProduct.lid_tmul, smul_eq_mul]
  exact congrArg (algebraMap R _) (one_mul _)

end RankOneOpenSmoke

section RankOneFiberSmoke
open TensorProduct GLCAffinePairing GLCRankOneFiber

local notation "A" => Polynomial ℚ

private noncomputable def origin : Ideal A := Ideal.span ({Polynomial.X} : Set A)

private instance : origin.IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X

local notation "κ" => IsLocalRing.ResidueField (Localization.AtPrime origin)
local notation "B" => MvPolynomial Unit A

-- This is the closed point X=0, not the generic point.
example : algebraMap A κ Polynomial.X = 0 := by
  rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime origin) κ,
    IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff]
  change Polynomial.X ∈ Ideal.comap (algebraMap A (Localization.AtPrime origin))
    (IsLocalRing.maximalIdeal (Localization.AtPrime origin))
  rw [Localization.AtPrime.comap_maximalIdeal (I := origin)]
  exact Ideal.subset_span (by simp)

example : Module.finrank κ (κ ⊗[A] A) = 1 ∧ Module.finrank κ (κ ⊗[A] A) = 1 :=
  residue_finranks_of_compatible A A A B origin
    (extendPairing A B A A (TensorProduct.lid A A).toLinearMap)
    (compatible_extendPairing A B A A (TensorProduct.lid A A).toLinearMap)
    ((extendPairingEquiv A A A B (TensorProduct.lid A A)).bijective)

end RankOneFiberSmoke

section RankOneContractionSmoke
open TensorProduct GLCAffineFiniteProjective GLCRankOneContraction

private noncomputable def scaledPairing : (ℚ ⊗[ℚ] ℚ) ≃ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).trans (LinearEquiv.smulOfNeZero ℚ ℚ (-2) (by norm_num))

-- The coevaluation must divide by -2; the bare unit tensor does not work.
private theorem scaled_inverse_one :
    scaledPairing.symm 1 = ((-1 / 2 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
  apply scaledPairing.injective
  rw [LinearEquiv.apply_symm_apply]
  norm_num [scaledPairing, LinearEquiv.trans_apply, TensorProduct.lid_tmul, smul_eq_mul]

example : contract ℚ ℚ ℚ scaledPairing.toLinearMap
    ((-1 / 2 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = LinearMap.id := by
  rw [← scaled_inverse_one]
  exact contract_inverse_one ℚ ℚ ℚ (LinearEquiv.refl ℚ ℚ) scaledPairing

example : contract ℚ ℚ ℚ scaledPairing.toLinearMap
    ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) (3 : ℚ) = -6 := by
  rw [contract_tmul]
  norm_num [scaledPairing, LinearEquiv.trans_apply, TensorProduct.lid_tmul, smul_eq_mul]

end RankOneContractionSmoke

section CoevaluationSmoke
open TensorProduct GLCAffineFiniteProjective
local notation "V" => ℚ × ℚ

private noncomputable def coordinatePairing : V ⊗[ℚ] V →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp
    (TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) +
      TensorProduct.map (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ))

-- The two factors are different, and both terms are needed for the identity.
private noncomputable def shearedCoevaluation : V ⊗[ℚ] V :=
  ((1, 1) : V) ⊗ₜ[ℚ] ((1, 0) : V) + ((0, 1) : V) ⊗ₜ[ℚ] ((-1, 1) : V)

private theorem sheared_contraction :
    contract ℚ V V coordinatePairing shearedCoevaluation = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  simp only [shearedCoevaluation, map_add, LinearMap.add_apply, contract_tmul,
    coordinatePairing, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, Prod.smul_mk, Prod.mk_add_mk,
    LinearMap.id_apply, smul_eq_mul]
  apply Prod.ext <;> dsimp <;> ring

example : Module.Finite ℚ V ∧ Module.Projective ℚ V :=
  finite_projective_of_contract_eq_id ℚ V V coordinatePairing shearedCoevaluation sheared_contraction

example : contract ℚ V V coordinatePairing (((1, 1) : V) ⊗ₜ[ℚ] ((1, 0) : V)) ≠
    LinearMap.id := by
  intro h
  have h' := congrArg Prod.snd (LinearMap.congr_fun h ((0, 1) : V))
  norm_num [contract_tmul, coordinatePairing, TensorProduct.lid_tmul, smul_eq_mul] at h'

open GLCFaithfulContraction GLCAffinePairing in
-- The transported two-term tensor contracts a nonconstant polynomial
-- vector without changing either coordinate.
example :
    let B := MvPolynomial Unit ℚ
    let x : B := MvPolynomial.X ()
    let u := x ⊗ₜ[ℚ] ((2, -3) : V)
    contract B (B ⊗[ℚ] V) (B ⊗[ℚ] V)
      (extendPairing ℚ B V V coordinatePairing)
      (extendCoevaluation ℚ B V V shearedCoevaluation) u = u := by
  dsimp only
  rw [contract_extend, sheared_contraction, GLCAmitsurHom.extend_tmul, LinearMap.id_apply]

open GLCFaithfulContraction in
example :
    let B := MvPolynomial Unit ℚ
    contract ℚ V V coordinatePairing shearedCoevaluation = LinearMap.id ↔
    contract B (B ⊗[ℚ] V) (B ⊗[ℚ] V)
      (GLCAffinePairing.extendPairing ℚ B V V coordinatePairing)
      (extendCoevaluation ℚ B V V shearedCoevaluation) = LinearMap.id :=
  contract_eq_id_iff_extend ℚ _ V V coordinatePairing shearedCoevaluation

end CoevaluationSmoke

section PairingSmoke
open GLCAffinePairing

local notation "B" => MvPolynomial Unit ℚ
local notation "V" => ℚ × ℚ

private noncomputable def mixedPairing : V ⊗[ℚ] V →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp
    (TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ))

-- Unlike the swapped input, the evaluation is 2 * (-7), scaled by X * X².
example :
    let x : B := MvPolynomial.X ()
    extendPairing ℚ B V V mixedPairing
      ((x ⊗ₜ[ℚ] ((2, -3) : V)) ⊗ₜ[B] ((x ^ 2) ⊗ₜ[ℚ] ((5, -7) : V))) =
        (x * x ^ 2) * algebraMap ℚ B (-14 : ℚ) := by
  dsimp only
  rw [extendPairing_tmul]
  congr 2
  norm_num [mixedPairing, TensorProduct.lid_tmul, smul_eq_mul]

-- The unit pairing remains an isomorphism after polynomial scalar extension.
example : Function.Bijective
    (extendPairing ℚ B ℚ ℚ (TensorProduct.lid ℚ ℚ).toLinearMap) :=
  (bijective_extendPairing_iff ℚ B ℚ ℚ _).mpr (TensorProduct.lid ℚ ℚ).bijective

end PairingSmoke

end AmitsurSmoke

section AmitsurModuleSmoke
open TensorProduct

local notation "P" => MvPolynomial Unit ℚ
local notation "V" => ℚ × ℚ

-- This uniquely descends the vector, including its nonzero second component.
example : ∃! m : V, GLCAmitsurModule.unit ℚ P V m =
    (1 : P) ⊗ₜ[ℚ] ((3, -1) : V) :=
  (GLCAmitsurModule.equalizer ℚ P V _).mp (by simp)

-- Multiplying the second basis vector by X gives a non-descending element.
example : GLCAmitsurModule.faceZero ℚ P V ((MvPolynomial.X () : P) ⊗ₜ[ℚ] ((0, 1) : V)) ≠
    GLCAmitsurModule.faceOne ℚ P V ((MvPolynomial.X () : P) ⊗ₜ[ℚ] ((0, 1) : V)) := by
  intro h
  obtain ⟨m, hm, _⟩ := (GLCAmitsurModule.equalizer ℚ P V _).mp h
  let pr : P ⊗[ℚ] V →ₗ[ℚ] P :=
    (TensorProduct.rid ℚ P).toLinearMap.comp ((LinearMap.snd ℚ ℚ ℚ).lTensor P)
  have hc : MvPolynomial.C m.2 = (MvPolynomial.X () : P) := by
    have hp' := congrArg pr hm
    simpa [pr, Algebra.smul_def] using hp'
  have hc' := congrArg (MvPolynomial.coeff (Finsupp.single () 1)) hc
  rw [MvPolynomial.coeff_C, MvPolynomial.coeff_X,
    if_neg ((Finsupp.single_ne_zero.mpr (one_ne_zero : (1 : ℕ) ≠ 0)).symm)] at hc'
  exact zero_ne_one hc'

end AmitsurModuleSmoke

section AmitsurHomSmoke
open TensorProduct

local notation "P" => MvPolynomial Unit ℚ
local notation "V" => ℚ × ℚ

-- The map (x,y) ↦ x − y descends, with a concrete check on a nonzero vector.
example :
    let f : V →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ
    let F := GLCAmitsurHom.extend ℚ P V ℚ f
    (∃! g : V →ₗ[ℚ] ℚ, GLCAmitsurHom.extend ℚ P V ℚ g = F) ∧
      F ((1 : P) ⊗ₜ[ℚ] ((2, 3) : V)) = (1 : P) ⊗ₜ[ℚ] (-1 : ℚ) := by
  intro f F
  exact ⟨(GLCAmitsurHom.compatible_iff_existsUnique ℚ P V ℚ F).mp
      (GLCAmitsurHom.compatible_extend ℚ P V ℚ f), by simp [F, f]; norm_num⟩

-- Multiplying the second-coordinate projection by X prevents descent.
example :
    let F := (MvPolynomial.X () : P) •
      GLCAmitsurHom.extend ℚ P V ℚ (LinearMap.snd ℚ ℚ ℚ)
    ¬ GLCAmitsurHom.Compatible ℚ P V ℚ F := by
  intro F h
  have hu := GLCAmitsurHom.unit_descend ℚ P V ℚ F h ((0, 1) : V)
  let n : ℚ := GLCAmitsurHom.descend ℚ P V ℚ F h (0, 1)
  change GLCAmitsurModule.unit ℚ P ℚ n = F (GLCAmitsurModule.unit ℚ P V (0, 1)) at hu
  have hc : (MvPolynomial.C n : P) = MvPolynomial.X () := by
    have hr := congrArg (TensorProduct.rid ℚ P) hu
    simpa [F, Algebra.smul_def, TensorProduct.smul_tmul'] using hr
  have ht := congrArg (MvPolynomial.coeff (Finsupp.single () 1)) hc
  rw [MvPolynomial.coeff_C, MvPolynomial.coeff_X,
    if_neg ((Finsupp.single_ne_zero.mpr (one_ne_zero : (1 : ℕ) ≠ 0)).symm)] at ht
  exact zero_ne_one ht

end AmitsurHomSmoke

section AmitsurIsoSmoke
open TensorProduct

local notation "P" => MvPolynomial Unit ℚ
local notation "V" => ℚ × ℚ

-- A signed swap is not its own inverse. Both descended values are checked.
example :
    let e : V ≃ₗ[ℚ] V :=
      ((LinearEquiv.neg ℚ).prodCongr (LinearEquiv.refl ℚ ℚ)).trans
        (LinearEquiv.prodComm ℚ ℚ ℚ)
    let F := GLCAmitsurIso.extend ℚ P V V e
    let h := GLCAmitsurIso.compatible_extend ℚ P V V e
    let d := GLCAmitsurIso.descend ℚ P V V F h
    let di := GLCAmitsurIso.descend ℚ P V V F.symm
      (GLCAmitsurIso.compatible_symm ℚ P V V F h)
    d (2, 3) = (3, -2) ∧ di (2, 3) = (-3, 2) := by
  intro e F h d di
  have hd : d = e := GLCAmitsurIso.extend_injective ℚ P V V
    (GLCAmitsurIso.extend_descend ℚ P V V F h)
  have hi : d.symm = di := GLCAmitsurIso.descend_symm ℚ P V V F h
  rw [← hi, hd]
  constructor <;> rfl

end AmitsurIsoSmoke

section AffineTripleFirstTowerSmoke
open CategoryTheory Opposite AlgebraicGeometry ModuleCat TensorProduct
open GLCAffineTildeFunctor GLCAffineTildeBaseChangeMap GLCAffinePullbackHom
open GLCAffineTripleFirstTower GLCAffineTripleScalar GLCAffineTildeHomUnique GLCAffinePullbackCoherence
local notation "BC" => Polynomial ℚ
local notation "CC" => (BC ⊗[ℚ] BC)
local notation "TC" => SlotRing ℚ BC Slot.first
private noncomputable abbrev MPFirstTowerRegression := ModuleCat.of BC (BC × BC)
private noncomputable abbrev MCC := GLCAffineLocalizedBaseChange.Over (S := CC) MPFirstTowerRegression
private noncomputable abbrev MTC := GLCAffineLocalizedBaseChange.Over (S := TC) MPFirstTowerRegression

-- The actual tilde morphism for cancellation acts on both entries of this numerator.
example :
    topApply (GLCAffineTildeFunctor.sheafIso
        (GLCAffinePullbackTower.cancelTensor (S := CC) (T := TC) MPFirstTowerRegression)).hom
      (numerator (GLCAffineLocalizedBaseChange.Over (S := TC) MCC) ⊤
        ((1 : TC) ⊗ₜ[CC] ((1 : CC) ⊗ₜ[BC] ((Polynomial.X, Polynomial.X^2) : MPFirstTowerRegression)))) =
      numerator MTC ⊤ ((1 : TC) ⊗ₜ[BC] ((Polynomial.X, Polynomial.X^2) : MPFirstTowerRegression)) :=
  cancel_first_sheaf_numerator ℚ BC MPFirstTowerRegression (Polynomial.X, Polynomial.X^2)

-- The iterated actual section maps give the same explicit tensor numerator.
example :
    topApply (viaFacePush ℚ BC MPFirstTowerRegression) (numerator MPFirstTowerRegression ⊤ (Polynomial.X, Polynomial.X^2)) =
      numerator MTC ⊤ ((1 : TC) ⊗ₜ[BC] ((Polynomial.X, Polynomial.X^2) : MPFirstTowerRegression)) :=
  viaFacePush_numerator ℚ BC MPFirstTowerRegression (Polynomial.X, Polynomial.X^2)

-- Cancelling the inner tensor uses the first-slot algebra map, not another slot.
example :
    GLCAffinePullbackTower.cancelTensor (S := CC) (T := TC) MPFirstTowerRegression
        ((1 : TC) ⊗ₜ[CC] ((1 : CC) ⊗ₜ[BC] ((Polynomial.X, Polynomial.X^2) : MPFirstTowerRegression))) =
      (1 : TC) ⊗ₜ[BC] ((Polynomial.X, Polynomial.X^2) : MPFirstTowerRegression) :=
  cancel_first_numerator ℚ BC MPFirstTowerRegression (Polynomial.X, Polynomial.X^2)


-- Compare the actual pullback paths for the polynomial-algebra first face.
example :
    viaFacePull ℚ BC MPFirstTowerRegression =
      (GLCAffinePullbackTower.pullAlong (GLCAffinePullbackTower.specTower
        (R := BC) (S := CC) (T := TC))).hom.app (tilde MPFirstTowerRegression) ≫
      pullToTensor (S := TC) MPFirstTowerRegression :=
  firstFaceViaPull_eq ℚ BC MPFirstTowerRegression

end AffineTripleFirstTowerSmoke

section AffineTripleSecondTowerSmoke
open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCAffineTripleSecondTower GLCAffineTripleScalar GLCAffinePullbackTower
open GLCSchemeModulePullback GLCAffineTildeFunctor GLCAffineTildeBaseChangeMap GLCAffinePullbackHom
local notation "BSF" => Polynomial ℚ
local notation "CSF" => SecondFaceRing ℚ BSF
local notation "TSF" => SlotRing ℚ BSF Slot.second
private noncomputable abbrev MSFSecondFace := ModuleCat.of BSF (BSF × BSF)
local notation "MCSF" => GLCAffineLocalizedBaseChange.Over (S := CSF) MSFSecondFace
local notation "fSF" => Spec.map (CommRingCat.ofHom (algebraMap BSF CSF))
local notation "gSF" => Spec.map (CommRingCat.ofHom (algebraMap CSF TSF))

-- The scalar acts through X in the right factor, not the left factor.
example : (algebraMap BSF CSF (Polynomial.X : BSF) : BSF ⊗[ℚ] BSF) =
    (1 : BSF) ⊗ₜ[ℚ] (Polynomial.X : BSF) :=
  right_algebraMap ℚ BSF Polynomial.X

-- Check the named comparison on the polynomial ring and a rank-two module.
example :
    (pull gSF).map (pullToTensor (S := CSF) MSFSecondFace) ≫
        (pullToTensor (S := TSF) MCSF ≫
          (sheafIso (cancelTensor (S := CSF) (T := TSF) MSFSecondFace)).hom) =
      (GLCAffinePullbackTower.pullAlong (specTower (R := BSF) (S := CSF) (T := TSF))).hom.app
          (tilde MSFSecondFace) ≫ pullToTensor (S := TSF) MSFSecondFace :=
  secondFacePullbackComparison ℚ BSF MSFSecondFace
end AffineTripleSecondTowerSmoke

section AffineTripleFace13Smoke
open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCAffineTripleFace13 GLCAffinePullbackTower
open GLCSchemeModulePullback GLCAffineTildeFunctor GLCAffineTildeBaseChangeMap GLCAffinePullbackHom
local notation "BFT" => Polynomial ℚ
local notation "CFT" i => FaceRing ℚ BFT i
local notation "TFT" i => TripleRing ℚ BFT i
private noncomputable abbrev MFTFace13 := ModuleCat.of BFT (BFT × BFT)
local notation "MCFT" i => GLCAffineLocalizedBaseChange.Over (S := CFT i) MFTFace13
local notation "fFT" i => Spec.map (CommRingCat.ofHom (algebraMap BFT (CFT i)))
local notation "gFT" i => Spec.map (CommRingCat.ofHom (algebraMap (CFT i) (TFT i)))

-- The right leg reaches the third tensor slot, not the second.
example : (algebraMap BFT (TFT Leg.right) (Polynomial.X : BFT) :
    (BFT ⊗[ℚ] BFT) ⊗[ℚ] BFT) =
    (1 : BFT ⊗[ℚ] BFT) ⊗ₜ[ℚ] (Polynomial.X : BFT) := rfl

-- Over the polynomial ring, both chosen projection maps have the checked comparison.
example (i : Leg) :
    (pull (gFT i)).map (pullToTensor (S := CFT i) MFTFace13) ≫
      (pullToTensor (S := TFT i) (MCFT i) ≫
        (sheafIso (cancelTensor (S := CFT i) (T := TFT i) MFTFace13)).hom) =
    (GLCAffinePullbackTower.pullAlong
      (specTower (R := BFT) (S := CFT i) (T := TFT i))).hom.app
        (tilde MFTFace13) ≫ pullToTensor (S := TFT i) MFTFace13 :=
  face13PullbackComparison ℚ BFT i MFTFace13
end AffineTripleFace13Smoke

section AffineTripleFace23Smoke
open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCAffineTripleFace23 GLCAffinePullbackTower
open GLCAffineTripleFace13 (Leg)
open GLCSchemeModulePullback GLCAffineTildeFunctor GLCAffineTildeBaseChangeMap GLCAffinePullbackHom
local notation "BFT" => Polynomial ℚ
local notation "CFT" i => FaceRing ℚ BFT i
local notation "TFT" i => TripleRing ℚ BFT i
private noncomputable abbrev MFTFace23 := ModuleCat.of BFT (BFT × BFT)
local notation "MCFT" i => GLCAffineLocalizedBaseChange.Over (S := CFT i) MFTFace23
local notation "fFT" i => Spec.map (CommRingCat.ofHom (algebraMap BFT (CFT i)))
local notation "gFT" i => Spec.map (CommRingCat.ofHom (algebraMap (CFT i) (TFT i)))

-- The left leg reaches the middle tensor slot, not the first.
example : (algebraMap BFT (TFT Leg.left) (Polynomial.X : BFT) :
    (BFT ⊗[ℚ] BFT) ⊗[ℚ] BFT) =
    ((1 : BFT) ⊗ₜ[ℚ] (Polynomial.X : BFT)) ⊗ₜ[ℚ] (1 : BFT) := rfl

-- The right leg reaches the third tensor slot, not the second.
example : (algebraMap BFT (TFT Leg.right) (Polynomial.X : BFT) :
    (BFT ⊗[ℚ] BFT) ⊗[ℚ] BFT) =
    (1 : BFT ⊗[ℚ] BFT) ⊗ₜ[ℚ] (Polynomial.X : BFT) := rfl

-- Over the polynomial ring, both chosen projection maps have the checked comparison.
example (i : Leg) :
    (pull (gFT i)).map (pullToTensor (S := CFT i) MFTFace23) ≫
      (pullToTensor (S := TFT i) (MCFT i) ≫
        (sheafIso (cancelTensor (S := CFT i) (T := TFT i) MFTFace23)).hom) =
    (GLCAffinePullbackTower.pullAlong
      (specTower (R := BFT) (S := CFT i) (T := TFT i))).hom.app
        (tilde MFTFace23) ≫ pullToTensor (S := TFT i) MFTFace23 :=
  face23PullbackComparison ℚ BFT i MFTFace23
end AffineTripleFace23Smoke

section AffineTransportedTransitionSmoke
open CategoryTheory AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineTildeFunctor GLCAffinePullbackNatural
open GLCAffineTransportedTransition
local notation "STr" => Spec (CommRingCat.of ℚ)
local notation "TTr" => Spec (CommRingCat.of (ℚ × ℚ))
local notation "qTr" => Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))
private noncomputable abbrev MTransportRegression := ModuleCat.of ℚ (ℚ × ℚ)
local notation "MTr" => MTransportRegression
local notation "ETr" => GLCAffineLocalizedBaseChange.Over (S := ℚ × ℚ) MTr

-- Instantiate the transport result for a nonidentity rank-two linear map
-- and the actual affine base-change comparison ℚ → ℚ × ℚ.
private noncomputable abbrev negAffineTransportRegression {Z : Scheme}
    (f : STr ⟶ Z) (K : Z.Modules) (α : (pull f).obj K ≅ tilde MTr) :=
  @transported_transition TTr STr Z qTr f f (qTr ≫ f) (qTr ≫ f)
    (ModuleCat ℚ) _ (tildeFunctor ℚ) (tensorFunctor ℚ (ℚ × ℚ) ⋙ tildeFunctor (ℚ × ℚ))
    K MTr MTr (tilde ETr) (tilde ETr) (pullToTensorNatIso (R := ℚ) (S := ℚ × ℚ))
    rfl rfl α α (LinearEquiv.neg (R := ℚ) (M := MTr)).toModuleIso

end AffineTransportedTransitionSmoke

section CechFace12ScalarModelSmoke
open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCAffineCechFace12Model GLCAffineTripleSheaf GLCAffineTildeFunctor
local notation "BFM" => Polynomial ℚ
local notation "TFM" => (BFM ⊗[ℚ] BFM) ⊗[ℚ] BFM
private noncomputable abbrev MFace12Model := ModuleCat.of BFM (BFM × BFM)

-- An actual Čech transition on the polynomial cover agrees with the extended
-- linear transition, for any coaction on the rank-two module.
example [Module ℚ MFace12Model] [IsScalarTower ℚ BFM MFace12Model]
    (D : GLCAmitsurCoaction.Datum ℚ BFM MFace12Model) :
    (leftModel ℚ BFM MFace12Model).inv ≫ (transition₁₂ ℚ BFM MFace12Model D).hom ≫
      (rightModel ℚ BFM MFace12Model).hom =
    (tildeFunctor TFM).map ((face12Extension ℚ BFM).map
      (GLCAffineCechTransition.cechTransition ℚ BFM MFace12Model D).toModuleIso.hom) :=
  transition12_conjugate ℚ BFM MFace12Model D
end CechFace12ScalarModelSmoke

section CechFace13ScalarModelSmoke
open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCAffineCechFace13Model GLCAffineTripleSheaf GLCAffineTildeFunctor
local notation "BFM" => Polynomial ℚ
local notation "TFM" => (BFM ⊗[ℚ] BFM) ⊗[ℚ] BFM
private noncomputable abbrev MFace13Model := ModuleCat.of BFM (BFM × BFM)

-- An actual Čech transition on the polynomial cover agrees with the extended
-- linear transition, for any coaction on the rank-two module.
example [Module ℚ MFace13Model] [IsScalarTower ℚ BFM MFace13Model]
    (D : GLCAmitsurCoaction.Datum ℚ BFM MFace13Model) :
    (leftModel ℚ BFM MFace13Model).inv ≫ (transition₁₃ ℚ BFM MFace13Model D).hom ≫
      (rightModel ℚ BFM MFace13Model).hom =
    (tildeFunctor TFM).map ((face13Extension ℚ BFM).map
      (GLCAffineCechTransition.cechTransition ℚ BFM MFace13Model D).toModuleIso.hom) :=
  transition13_conjugate ℚ BFM MFace13Model D
end CechFace13ScalarModelSmoke

section CechFace23ScalarModelSmoke
open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCAffineCechFace23Model GLCAffineTripleSheaf GLCAffineTildeFunctor
local notation "BFM" => Polynomial ℚ
local notation "TFM" => (BFM ⊗[ℚ] BFM) ⊗[ℚ] BFM
private noncomputable abbrev MFace23Model := ModuleCat.of BFM (BFM × BFM)

-- An actual Čech transition on the polynomial cover agrees with the extended
-- linear transition, for any coaction on the rank-two module.
example [Module ℚ MFace23Model] [IsScalarTower ℚ BFM MFace23Model]
    (D : GLCAmitsurCoaction.Datum ℚ BFM MFace23Model) :
    (leftModel ℚ BFM MFace23Model).inv ≫ (transition₂₃ ℚ BFM MFace23Model D).hom ≫
      (rightModel ℚ BFM MFace23Model).hom =
    (tildeFunctor TFM).map ((face23Extension ℚ BFM).map
      (GLCAffineCechTransition.cechTransition ℚ BFM MFace23Model D).toModuleIso.hom) :=
  transition23_conjugate ℚ BFM MFace23Model D
end CechFace23ScalarModelSmoke

section CechAlignmentToolsSmoke
open CategoryTheory ModuleCat GLCAffineCechAlignmentTools
private abbrev MAlignmentRegression := ModuleCat.of ℚ (ℚ × ℚ)
private noncomputable abbrev negAlignmentRegression : MAlignmentRegression ≅ MAlignmentRegression :=
  (LinearEquiv.neg (R := ℚ) (M := MAlignmentRegression)).toModuleIso

-- Two nonidentity model maps compose to the identity.
example : negAlignmentRegression ≪≫ negAlignmentRegression = Iso.refl MAlignmentRegression := by
  let x := Iso.refl MAlignmentRegression
  let n := negAlignmentRegression
  have hn : n.hom ≫ x.hom = x.hom ≫ n.hom := by simp [x]
  refine (cocycle_iff_model x x x n n x n.hom n.hom x.hom hn hn rfl).2 ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change -(-z) = z
  exact neg_neg z
end CechAlignmentToolsSmoke

section AmitsurCechGeneratorsSmoke
open TensorProduct GLCAffineOverlapModule GLCAffineCechTransition GLCAmitsurCechGenerators
local notation "PCG" => (ℚ ⊗[ℤ] (ℤ × ℤ))
local notation "DCG" => GLCAmitsurEffective.canonical ℤ ℚ (ℤ × ℤ)

-- A coefficient 2 and two distinct module coordinates survive the two-step route.
example :
    GLCAmitsurTriple.inner ℤ ℚ PCG DCG
      (insertMiddle ℤ ℚ PCG (rightEquiv ℤ ℚ PCG
        (cechTransition ℤ ℚ PCG DCG
          (leftTmul ℤ ℚ PCG 1 ((2 : ℚ) ⊗ₜ[ℤ] ((2, 3) : ℤ × ℤ)))))) =
    (2 : ℚ) ⊗ₜ[ℤ] ((1 : ℚ) ⊗ₜ[ℤ] ((1 : ℚ) ⊗ₜ[ℤ] ((2, 3) : ℤ × ℤ))) := by
  rw [cech_unit_generator_two_routes, cechTransition_unit,
    GLCAmitsurEffective.canonical_tmul, insertMiddle_tmul]
end AmitsurCechGeneratorsSmoke

section AffineTripleScalarSmoke
open CategoryTheory Opposite AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffineTripleOverlap GLCAffineOverlapScheme
open GLCAffineTripleScalar GLCAffineTildeBaseChangeMap GLCAffineTildeHomUnique
local notation "BS" => Polynomial ℚ
local notation "RS" => SlotRing ℚ BS Slot.second
private noncomputable abbrev MPS := ModuleCat.of BS (BS × BS)
private noncomputable abbrev MTS := GLCAffineLocalizedBaseChange.Over (S := RS) MPS

-- Scalar extension is by the middle insertion, not either outer one.
example :
    let x : BS := Polynomial.X
    (algebraMap BS RS x : (BS ⊗[ℚ] BS) ⊗[ℚ] BS) =
      ((1 : BS) ⊗ₜ[ℚ] x) ⊗ₜ[ℚ] (1 : BS) :=
  by
  intro x
  exact (slot_algebraMap ℚ BS Slot.second x).trans (insertion_second ℚ BS x)

-- The endpoint compared is the actual composite projection.
example :
    Nonempty ((pull (pair₁₂ ℚ BS ≫ second ℚ BS)).obj (tilde MPS) ≅ tilde MTS) :=
  ⟨endpointIso ℚ BS MPS Slot.second⟩

-- The actual section map reads a nonconstant, two-coordinate numerator.
example :
    (toPush (S := RS) MPS).val.app (op ⊤) (numerator MPS ⊤ (Polynomial.X, 2)) =
      numerator MTS ⊤ ((1 : RS) ⊗ₜ[BS] ((Polynomial.X, 2) : MPS)) :=
  endpoint_numerator ℚ BS MPS Slot.second (Polynomial.X, 2)
end AffineTripleScalarSmoke

section AffineTripleOverlapSmoke
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open GLCAffineOverlapScheme GLCAffineTripleOverlap
local notation "BR" => Polynomial ℚ

-- Distinct nonconstant entries check the slot of the unit in each of the three maps.
example :
    let x : BR := Polynomial.X
    ring₁₂ ℚ BR (x ⊗ₜ[ℚ] (x ^ 2)) = (x ⊗ₜ[ℚ] (x ^ 2)) ⊗ₜ[ℚ] (1 : BR) ∧
    ring₁₃ ℚ BR (x ⊗ₜ[ℚ] (x ^ 2)) = (x ⊗ₜ[ℚ] (1 : BR)) ⊗ₜ[ℚ] (x ^ 2) ∧
    ring₂₃ ℚ BR (x ⊗ₜ[ℚ] (x ^ 2)) = ((1 : BR) ⊗ₜ[ℚ] x) ⊗ₜ[ℚ] (x ^ 2) := by
  intro x
  exact ⟨ring₁₂_tmul ℚ BR x (x^2), ring₁₃_tmul ℚ BR x (x^2), ring₂₃_tmul ℚ BR x (x^2)⟩

-- The third projection is the same from the two overlapping pairs and
-- from the categorical fiber product.
example :
    pair₁₃ ℚ BR ≫ second ℚ BR = (tripleIso ℚ BR).hom ≫ pullback.snd _ _ ∧
    pair₂₃ ℚ BR ≫ second ℚ BR = (tripleIso ℚ BR).hom ≫ pullback.snd _ _ := by
  rw [tripleIso_hom_snd]
  exact ⟨pair₁₃_second ℚ BR, pair₂₃_second ℚ BR⟩

end AffineTripleOverlapSmoke

section AmitsurCoactionSmoke
open TensorProduct
local notation "P" => MvPolynomial Unit ℚ

-- The split coaction on the scalar algebra sends b to b ⊗ 1.
noncomputable def polynomialCoaction : GLCAmitsurCoaction.Datum ℚ P P where
  rho := {
    toFun := fun b => b ⊗ₜ[ℚ] (1 : P)
    map_add' := fun b c => TensorProduct.add_tmul b c 1
    map_smul' := fun _ _ => rfl }
  counit_rho b := by simp [GLCAmitsurCoaction.counit_tmul, smul_eq_mul]
  coassoc _ := rfl

example :
    (GLCAmitsurCoaction.splitEquiv ℚ P P polynomialCoaction (MvPolynomial.X ())).val =
      (MvPolynomial.X () : P) ⊗ₜ[ℚ] (1 : P) := rfl

example :
    (GLCAmitsurCoaction.splitEquiv ℚ P P polynomialCoaction).symm
      ⟨(MvPolynomial.X () : P) ⊗ₜ[ℚ] (1 : P), by rfl⟩ =
        MvPolynomial.X () := by
  rw [GLCAmitsurCoaction.splitEquiv_symm_apply, GLCAmitsurCoaction.counit_tmul]
  simp [smul_eq_mul]

-- The nonconstant overlap coordinate moves between the two factors.
example :
    GLCAmitsurOverlap.overlapEquiv ℚ P P polynomialCoaction
      ((MvPolynomial.X () : P) ⊗ₜ[ℚ] (1 : P)) =
        (1 : P) ⊗ₜ[ℚ] (MvPolynomial.X () : P) := by
  rw [GLCAmitsurOverlap.overlapEquiv_apply, GLCAmitsurOverlap.transition_tmul]
  change GLCAmitsurOverlap.rightScalar ℚ P P (MvPolynomial.X ())
    ((1 : P) ⊗ₜ[ℚ] (1 : P)) = _
  rw [GLCAmitsurOverlap.rightScalar_tmul]
  simp [smul_eq_mul]

example :
    (GLCAmitsurOverlap.overlapEquiv ℚ P P polynomialCoaction).symm
      ((1 : P) ⊗ₜ[ℚ] (MvPolynomial.X () : P)) =
        (MvPolynomial.X () : P) ⊗ₜ[ℚ] (1 : P) := by
  rw [GLCAmitsurOverlap.overlapEquiv_symm_apply, GLCAmitsurOverlap.transition_unit]
  rfl

private theorem polynomialTransition (b c : P) :
    GLCAmitsurOverlap.transition ℚ P P polynomialCoaction (b ⊗ₜ[ℚ] c) =
      c ⊗ₜ[ℚ] b := by
  rw [GLCAmitsurOverlap.transition_tmul]
  change GLCAmitsurOverlap.rightScalar ℚ P P b (c ⊗ₜ[ℚ] (1 : P)) = _
  rw [GLCAmitsurOverlap.rightScalar_tmul]
  simp [smul_eq_mul]

open GLCAffineCechTransition GLCAffineOverlapModule in
-- The double swap preserves the ring coordinates, but moves the module coefficient.
example :
    let x : P := MvPolynomial.X ()
    let z : P ⊗[ℚ] P := x ⊗ₜ[ℚ] (x ^ 2)
    cechTransition ℚ P P polynomialCoaction (leftTmul ℚ P P z (x ^ 3)) =
      (show RightRing ℚ P from (x * x ^ 3) ⊗ₜ[ℚ] (1 : P)) ⊗ₜ[P] (x ^ 2) := by
  dsimp only
  apply (rightEquiv ℚ P P).injective
  rw [cechTransition_apply, LinearEquiv.apply_symm_apply, leftEquiv_tmul, polynomialTransition,
    rightEquiv_tmul, one_smul, smul_eq_mul]

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
  GLCAffineCechSheaf GLCAffineCechTransition GLCAffineOverlapModule in
-- On the actual projection pullbacks, check the same nonconstant coordinate move
-- as in the linear test, now in the numerator of a section of the overlap sheaf.
example :
    let x : P := MvPolynomial.X ()
    let U : Opens (PrimeSpectrum.Top (RightRing ℚ P)) := ⊤
    let M := ModuleCat.of P P
    let z := leftTmul ℚ P P (x ⊗ₜ[ℚ] (x ^ 2)) (x ^ 3)
    let e := (firstPullIso ℚ P M).inv ≫ (cechSheafIso ℚ P M polynomialCoaction).hom ≫
      (secondPullIso ℚ P M).hom
    e.val.app (op U) (Tilde.const (ModuleCat.of (RightRing ℚ P) (LeftExtension ℚ P P))
        z 1 U (fun _ _ => Submonoid.one_mem _)) =
      Tilde.const (ModuleCat.of (RightRing ℚ P) (RightRing ℚ P ⊗[P] P))
        ((show RightRing ℚ P from (x * x ^ 3) ⊗ₜ[ℚ] (1 : P)) ⊗ₜ[P] (x ^ 2))
        1 U (fun _ _ => Submonoid.one_mem _) := by
  dsimp only
  rw [cechSheafIso_fraction]
  congr 1
  apply (rightEquiv ℚ P P).injective
  rw [cechTransition_apply, LinearEquiv.apply_symm_apply, leftEquiv_tmul, polynomialTransition,
    rightEquiv_tmul, one_smul, smul_eq_mul]

open CategoryTheory ModuleCat GLCAffineTripleSheaf GLCAffineTripleOverlap
  GLCAffinePullbackTower GLCAffineCechSheaf GLCSchemeModulePullback in
-- The nonconstant polynomial Čech datum gives these actual maps on the same
-- triple scheme; the face map on coordinates two and three is not an identity.
example :
    let M := ModuleCat.of P P
    (viaMiddle ℚ P M polynomialCoaction).hom =
      (transition₁₂ ℚ P M polynomialCoaction).hom ≫ (transition₂₃ ℚ P M polynomialCoaction).hom ∧
    ((pullAlong (pair₂₃_first ℚ P)).app (tilde M)).hom ≫
        (transition₂₃ ℚ P M polynomialCoaction).hom ≫
        ((pullAlong (pair₂₃_second ℚ P)).app (tilde M)).inv =
      (pull (pair₂₃ ℚ P)).map (cechSheafIso ℚ P M polynomialCoaction).hom := by
  intro M
  exact ⟨viaMiddle_hom ℚ P M polynomialCoaction, transition₂₃_conjugate ℚ P M polynomialCoaction⟩

-- Three different polynomial inputs check the order of all factors.
example :
    let x : P := MvPolynomial.X ()
    let S := GLCAmitsurTriple.swap ℚ P P
    let T := GLCAmitsurTriple.inner ℚ P P polynomialCoaction
    T (S (T (x ⊗ₜ[ℚ] ((x ^ 2) ⊗ₜ[ℚ] (2 : P))))) =
      (2 : P) ⊗ₜ[ℚ] ((x ^ 2) ⊗ₜ[ℚ] x) := by
  dsimp only
  rw [GLCAmitsurTriple.braid_apply]
  simp only [GLCAmitsurTriple.swap_tmul, GLCAmitsurTriple.inner_tmul, polynomialTransition]

open GLCAmitsurOverlapConverse in
example :
    let O := ofCoaction ℚ P P polynomialCoaction
    (toCoaction ℚ P P O).rho (MvPolynomial.X () : P) =
      (MvPolynomial.X () : P) ⊗ₜ[ℚ] (1 : P) := by
  dsimp only
  rw [toCoaction_ofCoaction_rho]
  rfl

open GLCAmitsurOverlapConverse in
example :
    let O := ofCoaction ℚ P P polynomialCoaction
    (ofCoaction ℚ P P (toCoaction ℚ P P O)).map
      ((MvPolynomial.X () : P) ⊗ₜ[ℚ] (2 : P)) =
        (2 : P) ⊗ₜ[ℚ] (MvPolynomial.X () : P) := by
  dsimp only
  rw [ofCoaction_toCoaction_map]
  exact polynomialTransition _ _

open GLCAmitsurOverlapRing in
example :
    let x : P := MvPolynomial.X ()
    semilinear ℚ P P polynomialCoaction
      (action ℚ P P (x ⊗ₜ[ℚ] (2 : P)) ((1 : P) ⊗ₜ[ℚ] (x ^ 2))) =
        ((2 : P) * x ^ 2) ⊗ₜ[ℚ] x := by
  dsimp only
  rw [semilinear_apply, transition_action, swapRing_tmul, polynomialTransition, action_tmul_tmul]
  simp [smul_eq_mul]

end AmitsurCoactionSmoke

section AmitsurEffectiveSmoke
open TensorProduct

local notation "RPoly" => MvPolynomial Unit ℚ
local notation "V" => ℚ × ℚ
local notation "W" => (RPoly ⊗[ℚ] V)

-- For a rank-two module, the concrete invariant comes from the base vector.
noncomputable def rankTwoInvariant :
    GLCAmitsurCoaction.invariants ℚ RPoly W (GLCAmitsurEffective.canonical ℚ RPoly V) :=
  ⟨(1 : RPoly) ⊗ₜ[ℚ] ((2, -3) : V), by rfl⟩

example :
    GLCAmitsurEffective.recover ℚ RPoly W (GLCAmitsurEffective.canonical ℚ RPoly V)
      ((MvPolynomial.X () : RPoly) ⊗ₜ[ℚ] rankTwoInvariant) =
    (MvPolynomial.X () : RPoly) ⊗ₜ[ℚ] ((2, -3) : V) := by
  rw [GLCAmitsurEffective.recover_tmul]
  change (MvPolynomial.X () : RPoly) • ((1 : RPoly) ⊗ₜ[ℚ] ((2, -3) : V)) = _
  rw [TensorProduct.smul_tmul']
  change ((MvPolynomial.X () : RPoly) * 1) ⊗ₜ[ℚ] ((2, -3) : V) = _
  rw [mul_one]

end AmitsurEffectiveSmoke

section AmitsurRoundTripSmoke
open TensorProduct

local notation "P" => MvPolynomial Unit ℚ
local notation "V" => ℚ × ℚ

-- Recovering the original base vector commutes with second projection.
example :
    let f : V →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ
    (GLCAmitsurRoundTrip.mapInvariants ℚ P (AlgebraTensorModule.lTensor P P f)
      (GLCAmitsurRoundTrip.canonical_preserves ℚ P f)
      (GLCAmitsurRoundTrip.baseEquiv ℚ P V (2, -3))).val =
        (1 : P) ⊗ₜ[ℚ] (-3 : ℚ) := by
  intro f
  rw [GLCAmitsurRoundTrip.baseEquiv_natural, GLCAmitsurRoundTrip.baseEquiv_val]
  rfl

-- The two comparisons cancel after extension, on a nonconstant tensor.
example :
    let x : P ⊗[ℚ] V := (MvPolynomial.X () : P) ⊗ₜ[ℚ] ((2, -3) : V)
    GLCAmitsurEffective.recover ℚ P (P ⊗[ℚ] V) (GLCAmitsurEffective.canonical ℚ P V)
      (AlgebraTensorModule.lTensor P P (GLCAmitsurRoundTrip.baseEquiv ℚ P V).toLinearMap x) =
      x := GLCAmitsurRoundTrip.roundTrip ℚ P V _

end AmitsurRoundTripSmoke

example : (𝟭 (Type)) ⋙ CategoryTheory.coyoneda.obj (Opposite.op (Fin 2)) ≅
    CategoryTheory.coyoneda.obj (Opposite.op (Fin 2)) :=
  GLC1.whittakerNormalization CategoryTheory.Adjunction.id (Fin 2) (CategoryTheory.Iso.refl _)

open GLCFoundations in
example :
    ((zeroDifferentialHomologyIso (fun j => (fieldMapping ℚ).homology j) (-1)).inv ≫
        HomologicalComplex.homologyMap (fieldCohomologyModelMap (fieldMapping ℚ)) (-1)).hom
      (fieldMappingClass ℚ) ≠ 0 := by
  rw [fieldCohomologyModelMap_homologyMap, Iso.inv_hom_id]
  exact fieldMappingClass_ne_zero ℚ

section PerfectSmoke
open GLCFoundations
variable [HasDerivedCategory.{0} (ModuleCat.{0} ℚ)]
local notation "Qℚ" => DerivedCategory.Q (C := ModuleCat ℚ)

example : FieldPerfect ((Qℚ).obj (fieldRankComplex ℚ (fun i => if i = -1 then 1 else 0))) := by
  apply (fieldRankComplex_perfect_iff _).mpr
  refine ⟨-1, -1, fun i hi => ?_⟩
  have hne : i ≠ -1 := by omega
  simp [hne]

example : ¬ FieldPerfect ((Qℚ).obj (fieldRankComplex ℚ (fun _ => 1))) := by
  intro h
  obtain ⟨lo, hi, hz⟩ := (fieldRankComplex_perfect_iff _).mp h
  exact Nat.one_ne_zero (hz (hi + 1) (Or.inr (by omega)))

open CategoryTheory.Limits in
example :
    let r : ℤ → ℕ := fun i => if i = -1 then 2 else if i = 0 then 1 else 0
    let X := (Qℚ).obj (fieldRankComplex ℚ r)
    ∃ I : ℤ → Type, Finite (Sigma I) ∧
      ∃ legs : ∀ s : Sigma I, (Qℚ).obj (fieldTerm ℚ s.1) ⟶ X,
        Nonempty (IsColimit (Cofan.mk X legs)) := by
  let r : ℤ → ℕ := fun i => if i = -1 then 2 else if i = 0 then 1 else 0
  have hr : ∃ lo hi : ℤ, ∀ i : ℤ, i < lo ∨ hi < i → r i = 0 := by
    refine ⟨-1, 0, fun i hi => ?_⟩
    have hn : i ≠ -1 := by omega
    have hz : i ≠ 0 := by omega
    simp [r, hn, hz]
  exact fieldPerfect_hasFiniteBasisPresentation (k := ℚ)
    ((Qℚ).obj (fieldRankComplex ℚ r)) ((fieldRankComplex_perfect_iff (k := ℚ) r).mpr hr)
example : CoproductFiniteSupport ℕ ((Qℚ).obj (unitComplex ℚ)) := by
  letI : CategoryTheory.Limits.HasCoproductsOfShape ℕ (DerivedCategory (ModuleCat ℚ)) :=
    derived_hasCoproducts
  intro _ t ht f
  exact ((coproductCompact_iff_finiteSupport ℕ _).mp
    (freeDerivedCoyoneda_preservesCoproducts ℚ ℕ)) t ht f
open CategoryTheory.Limits in
example : PreservesColimitsOfShape (Discrete ℕ)
    (preadditiveCoyoneda.obj (Opposite.op ((Qℚ).obj (fieldTerm ℚ (-2))))) :=
  fieldTermDerived_preservesCoproducts (k := ℚ) ℕ (-2)

open CategoryTheory.Limits in
example : ¬ (∀ J : Type, PreservesColimitsOfShape (Discrete J)
    (preadditiveCoyoneda.obj
      (Opposite.op ((Qℚ).obj (fieldRankComplex ℚ (fun _ => 1)))))) := by
  intro h
  have hp := (fieldPerfect_iff_coproductCompact (k := ℚ)
    ((Qℚ).obj (fieldRankComplex ℚ (fun _ => 1)))).mpr h
  obtain ⟨_, hi, hz⟩ := (fieldRankComplex_perfect_iff _).mp hp
  exact Nat.one_ne_zero (hz (hi + 1) (Or.inr (by omega)))
end PerfectSmoke

section ConeSmoke
open GLCFoundations CochainComplex CochainComplex.HomComplex

-- The first projection after the actual chain comparison detects the negative sign.
example :
    let W := zeroDifferentialComplex (fun _ => ModuleCat.of ℚ ℚ)
    let T := mappingCone (𝟙 W)
    let a := mappingCone.inl (𝟙 W)
    let z := mappingCone.liftCochain (𝟙 T) a (0 : Cochain W T (-2)) rfl
    let y := ((linearHomTargetConeIso ℚ W (𝟙 T)).hom.f (-1)).hom (δ (-2) (-1) z)
    let ψ := postcompose (R := ℚ) (F := W) (𝟙 T)
    (((mappingCone.fst ψ).1.v (-1) 0 rfl).hom y) ≠ Cochain.ofHom (mappingCone.inr (𝟙 W)) := by
  intro W T a z y ψ
  have hc := linearHomTargetConeIso_apply ℚ W (𝟙 T) (-1) (δ (-2) (-1) z)
  have hs := linearHomCone_signed_test ℚ
  have hsnd := congrArg Prod.snd hs.1
  intro h
  apply hs.2
  exact Prod.ext ((congrArg Prod.fst hc).symm.trans h) hsnd

-- Under the square (−𝟙, 𝟙) from 𝟙 T to −𝟙 T the shifted coordinate changes.
example :
    let W := zeroDifferentialComplex (fun _ => ModuleCat.of ℚ ℚ)
    let T := mappingCone (𝟙 W)
    let a := mappingCone.inl (𝟙 W)
    let z := δ (-2) (-1) (mappingCone.liftCochain (𝟙 T) a (0 : Cochain W T (-2)) rfl)
    let h : 𝟙 T ≫ 𝟙 T = (-𝟙 T) ≫ (-𝟙 T) := by simp
    let ψ := postcompose (R := ℚ) (F := W) (-𝟙 T)
    let y := ((linearHomTargetConeIso ℚ W (𝟙 T)).hom.f (-1)).hom z
    let y' := ((mappingCone.map (postcompose (𝟙 T)) ψ (postcompose (-𝟙 T)) (postcompose (𝟙 T))
      (postcompose_square ℚ W (𝟙 T) (-𝟙 T) (-𝟙 T) (𝟙 T) h)).f (-1)).hom y
    (((mappingCone.fst ψ).1.v (-1) 0 rfl).hom y') ≠
      (linearHomConeCoords ℚ W (𝟙 T) (-1) z).1 := by
  intro W T a z h ψ y y'
  obtain ⟨hout, hne, _⟩ := linearHomConeSquare_signed_test ℚ
  have hs := congrArg Prod.snd (linearHomCone_signed_test ℚ).1
  have ht := congrArg Prod.snd hout
  exact fun he => hne (Prod.ext he (ht.trans hs.symm))

-- The degree −2 comparison negates the nonzero left restriction of δz.
example :
    let W := zeroDifferentialComplex (fun _ => ModuleCat.of ℚ ℚ)
    let b : Cochain W W (-3) := Cochain.mk (fun _ _ _ => 𝟙 (ModuleCat.of ℚ ℚ))
    let dz := δ (-3) (-2) (mappingCone.descCochain (𝟙 W) (0 : Cochain W W (-4)) b rfl)
    let ψ := precompose (R := ℚ) (G := W) (𝟙 W)
    let y := ((linearHomSourceConeIso ℚ W (𝟙 W)).hom.f (-2)).hom dz
    let out := ((mappingCone.snd ψ).v (-3) (-3) (add_zero _)).hom y
    out ≠ (mappingCone.inl (𝟙 W)).comp dz rfl ∧
      ((out.v 0 (-3) rfl).hom (Rat.ofInt 1)) = Rat.ofInt (-1) := by
  intro W b dz ψ y out
  obtain ⟨h, he, hn⟩ := linearHomSourceCone_signed_test ℚ
  change (mappingCone.inl (𝟙 W)).comp dz rfl = b at h
  change out = -b at he
  rw [h]
  refine ⟨hn, ?_⟩
  rw [he, Cochain.neg_v]
  rfl

-- The bundled comparison and its target functor act on both signed coordinates.
example :
    let W := zeroDifferentialComplex (fun _ => ModuleCat.of ℚ ℚ)
    let a : Cochain W W (-3) := Cochain.mk (fun _ _ _ => 𝟙 (ModuleCat.of ℚ ℚ))
    let b : Cochain W W (-2) := Cochain.mk (fun _ _ _ => 𝟙 (ModuleCat.of ℚ ℚ))
    let z := mappingCone.descCochain (𝟙 W) a b rfl
    let ψ := precompose (R := ℚ) (G := W) (𝟙 W)
    let y := (((linearHomSourceConeNatIso ℚ (𝟙 W)).hom.app W).f (-2)).hom z
    let T := precomposeArrow ℚ (𝟙 W) ⋙ cochainConeFunctor (ModuleCat ℚ) ⋙
      CategoryTheory.shiftFunctor _ (-1 : ℤ)
    let out := moduleConeCoords ℚ ψ (-3) (((T.map (-𝟙 W)).f (-2)).hom y)
    (out.1.v 0 (-2) rfl).hom (Rat.ofInt 1) = Rat.ofInt (-1) ∧
      (out.2.v 0 (-3) rfl).hom (Rat.ofInt 1) = Rat.ofInt 1 := by
  intro W a b z ψ y T out
  have h : out = (-b, a) := (linearHomSourceConeTarget_signed_test ℚ).2.1
  rw [h]
  exact ⟨rfl, rfl⟩

-- In degree −2 the mixed action gives (−1, −1) on the graded line.
-- The source square alone gives (1, 1), and the target alone gives (−1, 1).
example :
    let W := zeroDifferentialComplex (fun _ => ModuleCat.of ℚ ℚ)
    let a : Cochain W W (-3) := Cochain.mk (fun _ _ _ => 𝟙 (ModuleCat.of ℚ ℚ))
    let b : Cochain W W (-2) := Cochain.mk (fun _ _ _ => 𝟙 (ModuleCat.of ℚ ℚ))
    let z := mappingCone.descCochain (𝟙 W) a b rfl
    let X := (Opposite.op (Arrow.mk (𝟙 W)), W)
    let Y := (Opposite.op (Arrow.mk (-𝟙 W)), W)
    let s := Arrow.homMk' (f := -𝟙 W) (g := 𝟙 W) (-𝟙 W) (𝟙 W) rfl
    let f : X ⟶ Y := (s.op, -𝟙 W)
    let e := linearHomSourceConeProdNatIso (A := ModuleCat ℚ) ℚ
    let T := precomposeArrowProd (A := ModuleCat ℚ) ℚ ⋙ cochainConeFunctor (ModuleCat ℚ) ⋙
      CategoryTheory.shiftFunctor _ (-1 : ℤ)
    let ψ := precompose (R := ℚ) (G := W) (-𝟙 W)
    let out := moduleConeCoords ℚ ψ (-3) (((e.hom.app X ≫ T.map f).f (-2)).hom z)
    (out.1.v 0 (-2) rfl).hom (Rat.ofInt 1) = Rat.ofInt (-1) ∧
      (out.2.v 0 (-3) rfl).hom (Rat.ofInt 1) = Rat.ofInt (-1) := by
  intro W a b z X Y s f e T ψ out
  have h : out = (-b, -a) := (linearHomSourceConeMixed_signed_test ℚ W W a b).2
  rw [h]
  exact ⟨rfl, rfl⟩

-- For the zero endomorphism of the field in degree zero, its degree −1
-- mapping class obstructs exactness in degree 0 after mapping out of the cone.
example :
    let U := unitComplex ℚ
    let K := singleAt (ModuleCat.of ℚ ℚ) (-1)
    let f : U ⟶ U := 0
    ¬ (linearHomComplex ℚ (mappingCone f) K).ExactAt 0 ∧
      ¬ QuasiIso (precompose (R := ℚ) (G := K) f) := by
  intro U K f
  have h := linearHomSourceCone_not_exactAt_of_precompose_zero ℚ K f
    (precompose_zero ℚ) 0 (fieldMappingClass ℚ) (fieldMappingClass_ne_zero ℚ)
  exact ⟨h, fun hf => h ((precompose_quasiIso_iff_linearHomSourceCone_acyclic ℚ K f).mp hf 0)⟩

-- The negative identity gives an acyclic mapping complex with the same target.
example :
    let U := unitComplex ℚ
    let K := singleAt (ModuleCat.of ℚ ℚ) (-1)
    (linearHomComplex ℚ (mappingCone (-𝟙 U)) K).Acyclic := by
  intro U K
  apply (precompose_quasiIso_iff_linearHomSourceCone_acyclic ℚ K (-𝟙 U)).mp
  letI : IsIso (-𝟙 U) := ⟨⟨-𝟙 U, by simp⟩⟩
  letI : QuasiIso (-𝟙 U) := (quasiIso_iff _).mpr (fun _ => inferInstance)
  exact precompose_field_quasiIso K (-𝟙 U)

-- The degree −1 field class obstructs contracting the cone of the zero map.
example :
    let U := unitComplex ℚ
    let f : U ⟶ U := 0
    let C := mappingCone f
    ¬ Nonempty (Homotopy (𝟙 C) 0) ∧ linearHomIdClass ℚ C ≠ 0 := by
  intro U f C
  let K := singleAt (ModuleCat.of ℚ ℚ) (-1)
  have hn : ¬ Nonempty (Homotopy (𝟙 C) 0) := by
    intro hc
    have h := (forall_precompose_quasiIso_iff_cone_contractible ℚ f).mpr hc K
    exact linearHomSourceCone_not_exactAt_of_precompose_zero ℚ K f
      (precompose_zero ℚ) 0 (fieldMappingClass ℚ) (fieldMappingClass_ne_zero ℚ)
      ((precompose_quasiIso_iff_linearHomSourceCone_acyclic ℚ K f).mp h 0)
  exact ⟨hn, fun h => hn ((linearHomIdClass_eq_zero_iff ℚ C).mp h)⟩

-- Test only at the cone of −𝟙 and recover both contractibility and equality in H⁰.
example :
    let U := unitComplex ℚ
    let C := mappingCone (-𝟙 U)
    Nonempty (Homotopy (𝟙 C) 0) ∧
      (cochainDgModel ℚ).hZeroClass (cochainCycleOfHom ℚ (𝟙 C)) =
        (cochainDgModel ℚ).hZeroClass (cochainCycleOfHom ℚ (0 : C ⟶ C)) := by
  intro U C
  letI : IsIso (-𝟙 U) := ⟨⟨-𝟙 U, by simp⟩⟩
  letI : QuasiIso (-𝟙 U) := (quasiIso_iff _).mpr (fun _ => inferInstance)
  have h := precompose_field_quasiIso C (-𝟙 U)
  exact ⟨(forall_precompose_quasiIso_iff_cone_contractible ℚ (-𝟙 U)).mp
      ((forall_precompose_quasiIso_iff_precompose_cone ℚ (-𝟙 U)).mpr h),
    (linearHomIdClass_eq_zero_iff_hZero ℚ C).mp
      ((precompose_cone_quasiIso_iff_idClass_eq_zero ℚ (-𝟙 U)).mp h)⟩

-- Adding the nonzero contractible complex Cone(𝟙 W) changes the strict
-- complex. The first inclusion nevertheless passes the single-target test.
open CategoryTheory.Limits in
example :
    let W := zeroDifferentialComplex (fun _ => ModuleCat.of ℚ ℚ)
    let T := mappingCone (𝟙 W)
    let i : W ⟶ W ⊞ T := biprod.inl
    ¬ IsIso i ∧
      IsIso ((HomotopyCategory.quotient _ _).map i) ∧
      QuasiIso (precompose (R := ℚ) (G := mappingCone i) i) ∧
      ∃ r : W ⊞ T ⟶ W, Nonempty (Homotopy (i ≫ r) (𝟙 W)) ∧
        Nonempty (Homotopy (r ≫ i) (𝟙 (W ⊞ T))) := by
  intro W T i
  have he := biprod_inl_homotopyEquivalence_of_contraction W T
    (mappingCone.homotopyToZeroOfId W)
  have hi := (isIso_quotient_map_iff_homotopyEquivalences i).mpr he
  have ht := (precompose_cone_quasiIso_iff_isIso_quotient_map ℚ i).mpr hi
  let e := homotopyEquivOfPrecomposeConeQuasiIso ℚ i ht
  refine ⟨?_, hi, ht, e.inv, ⟨e.homotopyHomInvId⟩, ⟨e.homotopyInvHomId⟩⟩
  intro h
  have hs : (biprod.snd : W ⊞ T ⟶ T) = 0 := by
    rw [← cancel_epi i, comp_zero]
    exact biprod.inl_snd
  have hid : 𝟙 T = 0 := by
    rw [← biprod.inr_snd (X := W) (Y := T), hs, comp_zero]
  have hz : 𝟙 (W.X 0) = 0 := by
    have h0 : 𝟙 (T.X 0) = 0 := congrArg (fun f => f.f 0) hid
    rw [← mappingCone.inr_f_snd_v (𝟙 W) 0,
      ← Category.comp_id ((mappingCone.inr (𝟙 W)).f 0), h0, comp_zero, zero_comp]
  exact one_ne_zero (show (1 : ℚ) = 0 from congrArg (fun f => f.hom (1 : ℚ)) hz)

-- On the rational line the boundary of the identity differs from
-- the standard triangle arrow. Acting by −𝟙 reverses the sign.
-- The square with left side −𝟙 and right side 𝟙 also reverses it.
open CategoryTheory.Limits in
example :
    let U := unitComplex ℚ
    let f : U ⟶ U := 0
    let Q := HomotopyCategory.quotient (ModuleCat ℚ) (ComplexShape.up ℤ)
    let z := sourceConeBoundary ℚ U f (Q.map (𝟙 U))
    let d := Q.map (mappingCone.triangle f).mor₃
    let h : f ≫ 𝟙 U = (-𝟙 U) ≫ f := by simp [f]
    z ≠ 0 ∧ Q.map (mappingCone.inr f) ≫ z = 0 ∧ z = -d ∧ z ≠ d ∧
      z ≫ homotopyShiftClass 1 (Q.map (-𝟙 U)) = d ∧
      Q.map (mappingCone.map f f (-𝟙 U) (𝟙 U) h) ≫ z = d ∧
      Q.map (mappingCone.map f f (-𝟙 U) (𝟙 U) h) ≫
        (z ≫ homotopyShiftClass 1 (Q.map (-𝟙 U))) = z := by
  intro U f Q z d comm
  obtain ⟨h₁, h₂, _⟩ := sourceConeHomotopy_exact ℚ U f
  have hn : z ≠ 0 := by
    intro hz
    obtain ⟨y, hy⟩ := (h₁ (Q.map (𝟙 U))).mp hz
    change Q.map (0 : U ⟶ U) ≫ y = Q.map (𝟙 U) at hy
    rw [Q.map_zero, zero_comp] at hy
    have hc := HomotopyCategory.homotopyOfEq (𝟙 U) (0 : U ⟶ U)
      (hy.symm.trans (Q.map_zero _ _).symm)
    have h := hc.homologyMap_eq 0
    rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at h
    let e : U.homology 0 ≅ ModuleCat.of ℚ ℚ :=
      HomologicalComplex.singleObjHomologySelfIso _ 0 (ModuleCat.of ℚ ℚ)
    have he : 𝟙 (ModuleCat.of ℚ ℚ) = 0 := by
      rw [← e.inv_hom_id, ← Category.id_comp e.hom, h, zero_comp, comp_zero]
    exact one_ne_zero (show (1 : ℚ) = 0 from congrArg (fun g => g.hom (1 : ℚ)) he)
  have hs : z = -d := by
    have h := sourceConeBoundary_triangle ℚ U f (Q.map (𝟙 U))
    rw [homotopyShiftClass_map, (CategoryTheory.shiftFunctor _ (1 : ℤ)).map_id U,
      Q.map_id (U⟦(1 : ℤ)⟧)] at h
    exact h.trans (congrArg Neg.neg (Category.comp_id d))
  refine ⟨hn, (h₂ z).mpr ⟨Q.map (𝟙 U), rfl⟩, hs, ?_, ?_, ?_, ?_⟩
  · intro he
    exact hn ((neg_eq_self ℚ _).mp (by rw [he]; exact hs.symm.trans he))
  · have h := sourceConeBoundary_naturality ℚ U f (Q.map (𝟙 U)) (Q.map (-𝟙 U))
    rw [← h, ← Q.map_comp, Category.id_comp, Q.map_neg, map_neg]
    change -z = d
    rw [hs, neg_neg]
  · have h := sourceConeBoundary_naturality_source ℚ U f f (-𝟙 U) (𝟙 U) comm (Q.map (𝟙 U))
    rw [← h, ← Q.map_comp, Category.comp_id, Q.map_neg, map_neg]
    change -z = d
    rw [hs, neg_neg]

  · have h := sourceConeBoundary_naturality_mixed ℚ U f f (-𝟙 U) (𝟙 U) comm
      (Q.map (𝟙 U)) (Q.map (-𝟙 U))
    rw [← h, ← Q.map_comp, ← Q.map_comp]
    simp [z]

end ConeSmoke

open GLCFoundations in
example :
    ∃ z : ((cochainDgModel (A := ModuleCat ℚ) ℚ).hom
        (unitComplex ℚ) (singleAt (ModuleCat.of ℚ ℚ) (-1))).homology (-1), z ≠ 0 :=
  ⟨fieldMappingClass ℚ, fieldMappingClass_ne_zero ℚ⟩

open GLCFoundations in
example (K : CochainComplex (ModuleCat.{0} ℚ) ℤ) (h : K.Acyclic) :
    (cochainDgModel ℚ).hZeroClass (cochainCycleOfHom ℚ (𝟙 K)) =
    (cochainDgModel ℚ).hZeroClass (cochainCycleOfHom ℚ (0 : K ⟶ K)) :=
  (cochainHZeroClass_eq_iff_homotopy ℚ _ _).mpr ⟨fieldAcyclicContraction K h⟩

open GLCFoundations in
example {K L : CochainComplex (ModuleCat.{0} ℚ) ℤ} (f : K ⟶ L) [QuasiIso f] :
    ∃ e : HomotopyEquiv K L, e.hom = f :=
  ⟨fieldQuasiIsoHomotopyEquiv f, fieldQuasiIsoHomotopyEquiv_hom f⟩

open GLCFoundations in
example {E F G H : CochainComplex (ModuleCat.{0} ℚ) ℤ}
    (f : E ⟶ F) (g : G ⟶ H) [QuasiIso f] [QuasiIso g] :
    IsIso (HomologicalComplex.homologyMap
      (precompose (R := ℚ) (G := G) f ≫ postcompose g) (-1)) := by
  letI := mapping_field_quasiIso f g
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance

open GLCFoundations CochainComplex.HomComplex in
example :
    let K : CochainComplex (ModuleCat ℚ) ℤ := zeroDifferentialComplex (fun _ => ModuleCat.of ℚ ℚ)
    ((((linearHomSourceShiftIso ℚ K K 1).hom.f 1).hom
      (Cochain.ofHom (𝟙 K))).v (-1) 0 (by decide)).hom (Rat.ofInt 1) = Rat.ofInt (-1) := by
  intro K
  rw [linearHomSourceShiftIso_one_id_component]
  change (-(LinearMap.id : ℚ →ₗ[ℚ] ℚ)) (Rat.ofInt 1) = Rat.ofInt (-1)
  rfl

open GLCFoundations CochainComplex.HomComplex in
example :
    let K : CochainComplex (ModuleCat ℚ) ℤ := zeroDifferentialComplex (fun _ => ModuleCat.of ℚ ℚ)
    let z : Cochain K K 1 := Cochain.mk (fun _ _ _ => 𝟙 (ModuleCat.of ℚ ℚ))
    ((((dgShiftHomMap ℚ K K 1).f 1).hom z).v 0 1 (by decide)).hom (Rat.ofInt 1) =
      Rat.ofInt (-1) := by
  intro K z
  rw [dgShiftHomMap_apply, Cochain.units_smul_v, Cochain.shift_v']
  dsimp only [z]
  rw [Cochain.mk_v, one_mul, Int.negOnePow_one, Units.neg_smul, one_smul]
  change (-(LinearMap.id : ℚ →ₗ[ℚ] ℚ)) (Rat.ofInt 1) = Rat.ofInt (-1)
  rfl

open GLCFoundations CochainComplex.HomComplex in
example :
    let K : CochainComplex (ModuleCat ℚ) ℤ := zeroDifferentialComplex (fun _ => ModuleCat.of ℚ ℚ)
    let z : Cochain K K 1 := Cochain.mk (fun _ _ _ => 𝟙 (ModuleCat.of ℚ ℚ))
    ((((dgShiftHomMap ℚ (K⟦(1 : ℤ)⟧) (K⟦(1 : ℤ)⟧) 1).f 1).hom
      (((dgShiftHomMap ℚ K K 1).f 1).hom z)).v 0 1 (by decide)).hom (Rat.ofInt 1) =
      Rat.ofInt 1 := by
  intro K z
  simp only [dgShiftHomMap_apply, Cochain.shift_units_smul, smul_smul, Int.units_mul_self,
    one_smul, Cochain.shift_v']
  dsimp only [z]
  rw [Cochain.mk_v]
  rfl

open GLCFoundations CategoryTheory.Limits in
example (E F G : CochainComplex (ModuleCat ℚ) ℤ) :
    ((biprod.inl ≫ (linearHomTargetBiprodIso ℚ E F G).inv ≫
      (linearHomTargetBiprodIso ℚ E F G).hom ≫ biprod.snd).f (-1)) = 0 := by
  rw [linearHomTargetBiprodIso_inl_inv_assoc, linearHomTargetBiprodIso_hom_snd,
    ← postcompose_comp, biprod.inl_snd, postcompose_zero, HomologicalComplex.zero_f]

open GLCFoundations CategoryTheory.Limits in
example (E F G : CochainComplex (ModuleCat ℚ) ℤ) :
    ((biprod.inr ≫ (linearHomSourceBiprodIso ℚ E F G).inv ≫
      (linearHomSourceBiprodIso ℚ E F G).hom ≫ biprod.fst).f (-1)) = 0 := by
  rw [linearHomSourceBiprodIso_inr_inv_assoc, linearHomSourceBiprodIso_hom_fst,
    ← precompose_comp, biprod.inl_snd, precompose_zero, HomologicalComplex.zero_f]
LEAN
lake env lean "$tmp/Audit.lean" > "$tmp/result" 2>&1 || {
    cat "$tmp/result"
    exit 1
}
cat "$tmp/result"
python3 - "$tmp/result" <<'PY'
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {
    "GLCAffineStalkTensor.tensorAtPrime",
    "GLCAffineStalkTensor.tensorAtPrime_tmul",
    "GLCAffineStalkTensor.StalkSource",
    "GLCAffineStalkTensor.unitTensor",
    "GLCAffineStalkTensor.stalkTensor",
    "GLCAffineStalkTensor.stalkTensor_numerator",
    "GLCAffineStalkTensor.stalkTensor_one",
    "GLCAffineTildeHomUnique.numerator",
    "GLCAffineTildeHomUnique.hom_ext_of_numerator",
    "GLCAffineTildeLocalQuotient.globalRingMap",
    "GLCAffineTildeLocalQuotient.Global",
    "GLCAffineTildeLocalQuotient.localNumerator",
    "GLCAffineTildeLocalQuotient.localNumerator_res",
    "GLCAffineTildeLocalQuotient.restrict_scalar",
    "GLCAffineTildeLocalQuotient.localNumerator_smul",
    "GLCAffineTildeLocalQuotient.scalar_isUnit",
    "GLCAffineTildeLocalQuotient.quotient",
    "GLCAffineTildeLocalQuotient.scalar_quotient",
    "GLCAffineTildeLocalQuotient.quotient_eq_iff",
    "GLCAffineTildeLocalQuotient.quotient_res",
    "GLCAffineTildeLocalQuotient.quotient_smul",
    "GLCAffineTildeQuotientOverlap.quotient_eq_of_cross",
    "GLCAffineTildeQuotientOverlap.quotient_eq_of_fibers",
    "GLCAffineTildeQuotientOverlap.quotient_eq_of_const",
    "GLCAffineTildeQuotientGluing.Chart",
    "GLCAffineTildeQuotientGluing.chart_cover",
    "GLCAffineTildeQuotientGluing.Chart.shrink",
    "GLCAffineTildeQuotientGluing.Chart.lift",
    "GLCAffineTildeQuotientGluing.existsUnique_onCharts",
    "GLCAffineTildeQuotientGluing.onSections",
    "GLCAffineTildeQuotientGluing.onSections_chart",
    "GLCAffineTildeQuotientGluing.onSections_const",
    "GLCAffineTildeQuotientGluing.onSections_res",
    "GLCAffineTildeQuotientAdd.denom_mul",
    "GLCAffineTildeQuotientAdd.const_add",
    "GLCAffineTildeQuotientAdd.localNumerator_add",
    "GLCAffineTildeQuotientAdd.quotient_add",
    "GLCAffineTildeQuotientAdd.onSections_add",
    "GLCAffineTildeQuotientSMul.sectionFraction",
    "GLCAffineTildeQuotientSMul.const_smul",
    "GLCAffineTildeQuotientSMul.quotient_smul_fraction",
    "GLCAffineTildeQuotientSMul.onSections_smul",
    "GLCAffineTildeFromGlobal.fromGlobal",
    "GLCAffineTildeFromGlobal.fromGlobal_fraction",
    "GLCAffineTildeFromGlobal.fromGlobal_numerator",
    "GLCAffineTildeHomEquiv.numeratorMap",
    "GLCAffineTildeHomEquiv.globalMap",
    "GLCAffineTildeHomEquiv.evaluate",
    "GLCAffineTildeHomEquiv.evaluate_apply",
    "GLCAffineTildeHomEquiv.homEquiv",
    "GLCAffineTildeHomEquiv.homEquiv_naturality",
    "GLCAffineTildeHomEquiv.homEquiv_apply",
    "GLCAffineTildeHomEquiv.homEquiv_naturality_source",
    "GLCAffinePushGlobal.app_top_const",
    "GLCAffinePushGlobal.pushGlobal",
    "GLCAffinePushGlobal.pushGlobal_apply",
    "GLCAffinePushGlobal.pushGlobal_natural",
    "GLCAffinePullbackHom.pushGlobalHom",
    "GLCAffinePullbackHom.pushGlobalHom_apply",
    "GLCAffinePullbackHom.tensorHom",
    "GLCAffinePullbackHom.tensorHom_apply",
    "GLCAffinePullbackHom.compareHom",
    "GLCAffinePullbackHom.toPush_numerator",
    "GLCAffinePullbackHom.compareHom_apply",
    "GLCAffinePullbackHom.pullToTensor_isIso",
    "GLCAffinePullbackNatural.tensorFunctor",
    "GLCAffinePullbackNatural.tensorFunctor_tmul",
    "GLCAffinePullbackNatural.toPush_natural",
    "GLCAffinePullbackNatural.pullToTensor_natural",
    "GLCAffinePullbackNatural.pullToTensorNatIso",
    "GLCAffinePullbackNatural.pullToTensorNatIso_hom_app",
    "GLCSchemeModuleComposition.pushCompIso",
    "GLCSchemeModuleComposition.pushCompIso_app",
    "GLCSchemeModuleComposition.schemeAdj",
    "GLCSchemeModuleComposition.pullCompIso",
    "GLCSchemeModuleComposition.pullCompIso_homEquiv",
    "GLCAffinePullbackTower.pullAlong",
    "GLCAffinePullbackTower.pushAlong",
    "GLCAffinePullbackTower.pullAlong_transpose",
    "GLCAffinePullbackTower.pushAlong_top",
    "GLCAffinePullbackTower.specTower",
    "GLCAffinePullbackTower.cancelTensor",
    "GLCAffinePullbackTower.cancelTensor_tmul",
    "GLCAffinePullbackTower.cancelTensor_natural",
    "GLCAffinePullbackTower.cancelTensorNatIso",
    "GLCAffinePullbackCoherence.topApply",
    "GLCAffinePullbackCoherence.top_iter",
    "GLCAffinePullbackCoherence.iterated_pull_transpose",
    "GLCAffinePullbackTowerPaths.direct_numerator",
    "GLCAffinePullbackTowerPaths.iterated_numerator",
    "GLCAffinePullbackTowerPaths.transposes_equal",
    "GLCAffinePullbackTowerPaths.tower_path",
    "GLCAffineReuse.evalGlobal",
    "GLCAffineReuse.evalGlobal_naturality",
    "GLCAffineReuse.hom_ext_of_globalMap",
    "GLCAffineReuse.epi_of_globalMap_surjective",
    "GLCAffineReuse.epi_evalGlobal_tilde",
    "GLCAffineReuse.localized_of_square",
    "GLCAffineReuse.localized_iff_of_square",
    "GLCAffineReuse.moduleOn",
    "GLCAffineReuse.restrictOn",
    "GLCAffineReuse.isoOn",
    "GLCAffineReuse.localizes_basicOpen_iff",
    "GLCAffineCechSheaf.firstPullIso",
    "GLCAffineCechSheaf.secondPullIso",
    "GLCAffineCechSheaf.cechSheafIso",
    "GLCAffineCechSheaf.cechSheafIso_conjugate",
    "GLCAffineCechSheaf.cechSheafIso_fraction",
    "GLCAffineTripleOverlap.ring₁₂",
    "GLCAffineTripleOverlap.ring₁₃",
    "GLCAffineTripleOverlap.ring₂₃",
    "GLCAffineTripleOverlap.ring₁₂_tmul",
    "GLCAffineTripleOverlap.ring₁₃_tmul",
    "GLCAffineTripleOverlap.ring₂₃_tmul",
    "GLCAffineTripleOverlap.pair₁₂",
    "GLCAffineTripleOverlap.pair₁₃",
    "GLCAffineTripleOverlap.pair₂₃",
    "GLCAffineTripleOverlap.point₃",
    "GLCAffineTripleOverlap.pair₁₃_first",
    "GLCAffineTripleOverlap.pair₂₃_first",
    "GLCAffineTripleOverlap.pair₁₃_second",
    "GLCAffineTripleOverlap.pair₂₃_second",
    "GLCAffineTripleOverlap.triple_isPullback",
    "GLCAffineTripleOverlap.tripleIso",
    "GLCAffineTripleOverlap.tripleIso_hom_fst",
    "GLCAffineTripleOverlap.tripleIso_hom_snd",
    "GLCAffineTripleSheaf.transportPair",
    "GLCAffineTripleSheaf.transportPair_conjugate",
    "GLCAffineTripleSheaf.transition₁₂",
    "GLCAffineTripleSheaf.transition₁₃",
    "GLCAffineTripleSheaf.transition₂₃",
    "GLCAffineTripleSheaf.viaMiddle",
    "GLCAffineTripleSheaf.viaMiddle_hom",
    "GLCAffineTripleSheaf.transition₁₃_conjugate",
    "GLCAffineTripleSheaf.transition₂₃_conjugate",
    "GLCAffineTripleScalar.Slot",
    "GLCAffineTripleScalar.insertion",
    "GLCAffineTripleScalar.insertion_first",
    "GLCAffineTripleScalar.insertion_second",
    "GLCAffineTripleScalar.insertion_third",
    "GLCAffineTripleScalar.SlotRing",
    "GLCAffineTripleScalar.slot_algebraMap",
    "GLCAffineTripleScalar.endpoint",
    "GLCAffineTripleScalar.endpoint_eq_spec",
    "GLCAffineTripleScalar.endpointIso",
    "GLCAffineTripleScalar.endpoint_numerator",
    "GLCAffineTripleFirstTower.face₁₂Algebra",
    "GLCAffineTripleFirstTower.firstTower",
    "GLCAffineTripleFirstTower.face₁₂_algebraMap",
    "GLCAffineTripleFirstTower.face₁₂_eq_spec",
    "GLCAffineTripleFirstTower.first_eq_spec",
    "GLCAffineTripleFirstTower.firstPullAlong",
    "GLCAffineTripleFirstTower.cancel_first_numerator",
    "GLCAffineTripleFirstTower.cancel_first_sheaf_numerator",
    "GLCAffineTripleFirstTower.viaFacePush",
    "GLCAffineTripleFirstTower.viaFacePull",
    "GLCAffineTripleFirstTower.viaFacePull_transpose",
    "GLCAffineTripleFirstTower.directFacePush",
    "GLCAffineTripleFirstTower.viaFacePush_numerator",
    "GLCAffineTripleFirstTower.firstFaceViaPull_eq",
    "GLCAffineTripleFirstTower.firstFacePullbackComparison",
    "GLCAffineTripleSecondTower.SecondFaceRing",
    "GLCAffineTripleSecondTower.faceRing",
    "GLCAffineTripleSecondTower.rightAlgebra",
    "GLCAffineTripleSecondTower.faceAlgebra",
    "GLCAffineTripleSecondTower.secondTower",
    "GLCAffineTripleSecondTower.second_eq_spec",
    "GLCAffineTripleSecondTower.face_eq_spec",
    "GLCAffineTripleSecondTower.right_algebraMap",
    "GLCAffineTripleSecondTower.secondFacePullbackComparison",
    "GLCAffineTripleFace13.Leg.slot",
    "GLCAffineTripleFace13.FaceRing",
    "GLCAffineTripleFace13.TripleRing",
    "GLCAffineTripleFace13.insertionAtFace",
    "GLCAffineTripleFace13.faceCommRing",
    "GLCAffineTripleFace13.tripleCommRing",
    "GLCAffineTripleFace13.legAlgebra",
    "GLCAffineTripleFace13.faceAlgebra",
    "GLCAffineTripleFace13.endpointAlgebra",
    "GLCAffineTripleFace13.scalarTower",
    "GLCAffineTripleFace13.projection",
    "GLCAffineTripleFace13.projection_eq_spec",
    "GLCAffineTripleFace13.face_eq_spec",
    "GLCAffineTripleFace13.endpoint_eq_spec",
    "GLCAffineTripleFace13.face13PullbackComparison",
    "GLCAffineTripleFace23.slot",
    "GLCAffineTripleFace23.FaceRing",
    "GLCAffineTripleFace23.TripleRing",
    "GLCAffineTripleFace23.faceCommRing",
    "GLCAffineTripleFace23.tripleCommRing",
    "GLCAffineTripleFace23.legAlgebra",
    "GLCAffineTripleFace23.faceAlgebra",
    "GLCAffineTripleFace23.endpointAlgebra",
    "GLCAffineTripleFace23.scalarTower",
    "GLCAffineTripleFace23.projection",
    "GLCAffineTripleFace23.projection_eq_spec",
    "GLCAffineTripleFace23.face_eq_spec",
    "GLCAffineTripleFace23.endpoint_eq_spec",
    "GLCAffineTripleFace23.face23PullbackComparison",
    "GLCAffineTransportedTransition.commute_of_routes",
    "GLCAffineTransportedTransition.transported_transition",
    "GLCAffineCechFace12Model.iteratedEndpoint",
    "GLCAffineCechFace12Model.iteratedEndpoint_route",
    "GLCAffineCechFace12Model.iterated_transition",
    "GLCAffineCechFace12Model.face12Algebra",
    "GLCAffineCechFace12Model.face12Extension",
    "GLCAffineCechFace12Model.pair12_eq_spec",
    "GLCAffineCechFace12Model.leftModel",
    "GLCAffineCechFace12Model.rightModel",
    "GLCAffineCechFace12Model.transition12_model",
    "GLCAffineCechFace12Model.transition12_conjugate",
    "GLCAffineCechFace13Model.face13Algebra",
    "GLCAffineCechFace13Model.face13Extension",
    "GLCAffineCechFace13Model.pair13_eq_spec",
    "GLCAffineCechFace13Model.leftModel",
    "GLCAffineCechFace13Model.rightModel",
    "GLCAffineCechFace13Model.transition13_model",
    "GLCAffineCechFace13Model.transition13_conjugate",
    "GLCAffineCechFace23Model.face23Algebra",
    "GLCAffineCechFace23Model.face23Extension",
    "GLCAffineCechFace23Model.pair23_eq_spec",
    "GLCAffineCechFace23Model.leftModel",
    "GLCAffineCechFace23Model.rightModel",
    "GLCAffineCechFace23Model.transition23_model",
    "GLCAffineCechFace23Model.transition23_conjugate",
    "GLCAffineCechAlignmentTools.change_models",
    "GLCAffineCechAlignmentTools.cocycle_iff_model",
    "GLCAmitsurCechGenerators.insertMiddle",
    "GLCAmitsurCechGenerators.insertMiddle_tmul",
    "GLCAmitsurCechGenerators.inner_insertMiddle",
    "GLCAmitsurCechGenerators.inner_insertMiddle_rho",
    "GLCAmitsurCechGenerators.cech_unit_generator_two_routes",
    "GLCAffineTildeBaseChangeAgreement.toPush_frame",
    "GLCAffineTildeBaseChangeAgreement.pullToTensor_eq_baseChange",
    "GLCAffineTildeBaseChangeAgreement.pullToTensor_isIso_of_frame",
    "GLCAffineTildeBaseChangeMap.onSections",
    "GLCAffineTildeBaseChangeMap.onSectionsLinear",
    "GLCAffineTildeBaseChangeMap.toPush",
    "GLCAffineTildeBaseChangeMap.toPush_fraction",
    "GLCAffineTildeBaseChangeMap.pullToTensor",
    "GLCAffineTildeBaseChangeMap.pullToTensor_transpose",
    "GLCAffineLocalizedBaseChange.numerator",
    "GLCAffineLocalizedBaseChange.denom",
    "GLCAffineLocalizedBaseChange.atPrime",
    "GLCAffineLocalizedBaseChange.atPrime_numerator",
    "GLCAffineLocalizedBaseChange.atPrime_fraction",
    "GLCAffineLocalizedBaseChange.localScalars",
    "GLCAffineLocalizedBaseChange.atPrime_local_smul",
    "GLCAffineFramedBaseChange.tensorFrame",
    "GLCAffineFramedBaseChange.tensorFrame_tmul",
    "GLCAffineFramedBaseChange.tensorFrame_symm_one",
    "GLCAffineFramedBaseChange.transition_tensorFrame",
    "GLCAffineFramedBaseChange.baseChange",
    "GLCAffineFramedBaseChange.baseChange_hom_frame",
    "GLCAffineFramedBaseChange.baseChange_independent",
    "GLCAffineFramedBaseChange.baseChange_inv_fraction",
    "GLCSchemeFrameChange.transition",
    "GLCSchemeFrameChange.frame_onGlobal",
    "GLCSchemeFrameChange.frameIso_transition",
    "GLCSchemeFrameChange.frameIso_change",
    "GLCSchemeFrameChange.pullFrame_change",
    "GLCSchemeFrameChange.pullFrame_transition",
    "GLCSchemeModuleScalar.scalar",
    "GLCSchemeModuleScalar.scalar_app",
    "GLCSchemeModuleScalar.scalar_atOne",
    "GLCSchemeModuleScalar.toPushUnit_scalar",
    "GLCSchemeModuleScalar.pullUnitIso_scalar",
    "GLCSchemeModuleScalar.pullUnitIso_specScalar",
    "GLCSchemeModulePullback.ringMap",
    "GLCSchemeModulePullback.push_isRightAdjoint",
    "GLCSchemeModulePullback.toPushUnit",
    "GLCSchemeModulePullback.toPushUnit_app",
    "GLCSchemeModulePullback.toPushUnit_specFraction",
    "GLCSchemeModulePullback.sectionsTop",
    "GLCSchemeModulePullback.pushTop",
    "GLCSchemeModulePullback.unitAdjointEquiv",
    "GLCSchemeModulePullback.unitAdjointEquiv_comp",
    "GLCSchemeModulePullback.pullUnitIso",
    "GLCSchemeModulePullback.pullUnitIso_transpose",
    "GLCSchemeModulePullback.pullFrame",
    "GLCAffineTildeUnit.atPrime",
    "GLCAffineTildeUnit.atPrime_numerator",
    "GLCAffineTildeUnit.atPrime_chart",
    "GLCAffineTildeUnit.atPrime_fraction",
    "GLCAffineTildeUnit.atPrime_local_smul",
    "GLCAffineTildeUnit.sections",
    "GLCAffineTildeUnit.sheafIso",
    "GLCAffineTildeUnit.sheafIso_fraction",
    "GLCAffineTildeUnit.frameIso",
    "GLCAffineTildeUnit.frameIso_fraction",
    "GLCAffineTildeFunctor.atPoint_id",
    "GLCAffineTildeFunctor.atPoint_comp",
    "GLCAffineTildeFunctor.tildeFunctor",
    "GLCAffineTildeFunctor.sheafIso",
    "GLCAffineTildeFunctor.sheafIso_const",
    "GLCAffineTildeFunctor.stalkIso_natural",
    "GLCAffineTildeSheafMap.atPoint_mk",
    "GLCAffineTildeSheafMap.atPoint_local_smul",
    "GLCAffineTildeSheafMap.onSheafSections",
    "GLCAffineTildeSheafMap.sheafMap",
    "GLCAffineTildeSheafMap.sheafMap_app",
    "GLCAffineTildeMap.atPoint",
    "GLCAffineTildeMap.onSections",
    "GLCAffineTildeMap.onSections_apply",
    "GLCAffineTildeMap.onSections_res",
    "GLCAffineTildeMap.tildeMap",
    "GLCAffineTildeMap.onSections_toOpen",
    "GLCAffineTildeMap.onSections_const",
    "GLCAffineTildeMap.tildeMap_germ",
    "GLCRankOneTensor.product",
    "GLCRankOneTensor.product_coeff",
    "GLCRankOneTensor.invariantProduct",
    "GLCRankOneTensor.invariantProduct_val",
    "GLCRankOneTensor.tensorMap",
    "GLCRankOneTensor.tensorMap_tmul",
    "GLCRankOneTensor.upstairs",
    "GLCRankOneTensor.recover_tensorMap",
    "GLCRankOneTensor.tensorMap_bijective",
    "GLCRankOneTensor.tensorIso",
    "GLCRankOneTensor.tensorIso_tmul",
    "GLCRankOneFramedObject.framedDatum",
    "GLCRankOneFramedObject.framedCocycle",
    "GLCRankOneFramedObject.framedCocycle_datum",
    "GLCRankOneFramedObject.framedCocycle_rho_tmul",
    "GLCRankOneFramedObject.frame_preserves",
    "GLCRankOneFramedObject.inverseFrame_preserves",
    "GLCRankOneFramedObject.baseRecovery",
    "GLCRankOneFramedObject.baseRecovery_val",
    "GLCRankOneFramedObject.recover_baseRecovery",
    "GLCRankOneIso.scalar_id",
    "GLCRankOneIso.framedMap_comp",
    "GLCRankOneIso.scalar_comp",
    "GLCRankOneIso.unitOfIso",
    "GLCRankOneIso.unitOfIso_val",
    "GLCRankOneIso.isoEquiv",
    "GLCRankOneIso.reframe_eq_of_compatible",
    "GLCRankOneIso.nonempty_iso_iff_reframe",
    "GLCRankOneHom.framedMap",
    "GLCRankOneHom.framedMap_recover",
    "GLCRankOneHom.framedMap_invariant",
    "GLCRankOneHom.scalar",
    "GLCRankOneHom.framedMap_scalar",
    "GLCRankOneHom.framedMap_intertwines",
    "GLCRankOneHom.scalar_compatible",
    "GLCRankOneHom.invariantMap_scalar",
    "GLCRankOneHom.scalar_invariantMap",
    "GLCRankOneHom.homEquiv",
    "GLCRankOneGauge.coboundary",
    "GLCRankOneGauge.coboundary_val",
    "GLCRankOneGauge.coboundary_one",
    "GLCRankOneGauge.coboundary_mul",
    "GLCRankOneGauge.coboundary_cocycle",
    "GLCRankOneGauge.reframe",
    "GLCRankOneGauge.reframe_coeff",
    "GLCRankOneGauge.reframe_one",
    "GLCRankOneGauge.reframe_mul",
    "GLCRankOneGauge.reframe_inverse",
    "GLCRankOneGauge.reframe_compatible",
    "GLCRankOneGauge.reframeIso",
    "GLCRankOneGauge.reframeIso_val",
    "GLCRankOneGauge.reframeIso_mul_val",
    "GLCRankOneFrameChange.Compatible",
    "GLCRankOneFrameChange.invariantMap",
    "GLCRankOneFrameChange.invariantMap_val",
    "GLCRankOneFrameChange.compatible_inverse",
    "GLCRankOneFrameChange.invariantEquiv",
    "GLCRankOneFrameChange.invariantEquiv_val",
    "GLCRankOneFrameChange.invariantEquiv_symm_val",
    "GLCRankOneFrameChange.recover_invariantMap",
    "GLCRankOneUnitCocycle.collapse",
    "GLCRankOneUnitCocycle.collapse_tmul",
    "GLCRankOneUnitCocycle.collapse_face12",
    "GLCRankOneUnitCocycle.collapse_face23",
    "GLCRankOneUnitCocycle.collapse_face13",
    "GLCRankOneUnitCocycle.coefficient_normalized",
    "GLCRankOneUnitCocycle.coefficient_cocycle",
    "GLCRankOneUnitCocycle.coefficient_mul_swap",
    "GLCRankOneUnitCocycle.ofDatum",
    "GLCRankOneUnitCocycle.ofDatum_coefficient",
    "GLCRankOneUnitCocycle.ofDatum_inverse_coefficient",
    "GLCRankOneUnitCocycle.datum_ofDatum",
    "GLCRankOneUnitCocycle.ofDatum_datum",
    "GLCRankOneUnitCocycle.cocycleEquivDatum",
    "GLCRankOneUnitCocycle.face12",
    "GLCRankOneUnitCocycle.face13",
    "GLCRankOneUnitCocycle.face23",
    "GLCRankOneUnitCocycle.diagonal",
    "GLCRankOneUnitCocycle.face12_tmul",
    "GLCRankOneUnitCocycle.face13_tmul",
    "GLCRankOneUnitCocycle.face23_tmul",
    "GLCRankOneUnitCocycle.diagonal_tmul",
    "GLCRankOneUnitCocycle.Cocycle",
    "GLCRankOneUnitCocycle.datum",
    "GLCRankOneUnitCocycle.datum_rho",
    "GLCRankOneUnitCocycle.datum_rho_one",
    "GLCRankOneUnitCocycle.inverse",
    "GLCRankOneUnitCocycle.invariant_chart_cover",
    "GLCRankOneInvariantPairing.rho_mul_coefficient",
    "GLCRankOneInvariantPairing.product_equalizes",
    "GLCRankOneInvariantPairing.existsUnique_product",
    "GLCRankOneInvariantPairing.multiplicationPairing",
    "GLCRankOneInvariantPairing.multiplicationPairing_tmul",
    "GLCRankOneInvariantPairing.multiplicationPairing_compatible",
    "GLCRankOneInvariantPairing.invariant_chart_cover",
    "GLCRankOneOpen.chartOfUnit",
    "GLCRankOneOpen.chartOfUnit_apply",
    "GLCRankOneOpen.chartAway",
    "GLCRankOneOpen.chartAway_tmul",
    "GLCRankOneOpen.exists_coordinate_notMem",
    "GLCRankOneOpen.exists_chart_cover",
    "GLCRankOneOpen.exists_chart_cover_of_compatible",
    "GLCRankOneFiber.extendPairingEquiv",
    "GLCRankOneFiber.extendPairingEquiv_toLinearMap",
    "GLCRankOneFiber.field_finranks",
    "GLCRankOneFiber.descendPairingEquiv",
    "GLCRankOneFiber.field_finranks_of_compatible",
    "GLCRankOneFiber.residue_finranks_of_compatible",
    "GLCRankOneContraction.contract_apply_of_generator",
    "GLCRankOneContraction.contract_apply_of_chart",
    "GLCRankOneContraction.contract_inverse_one",
    "GLCRankOneContraction.finite_projective_of_rankOne_chart",
    "GLCFaithfulContraction.extendCoevaluation",
    "GLCFaithfulContraction.extendCoevaluation_tmul",
    "GLCFaithfulContraction.pairing_extendCoevaluation",
    "GLCFaithfulContraction.contract_extend",
    "GLCFaithfulContraction.contract_eq_id_iff_extend",
    "GLCFaithfulContraction.finite_projective_of_extend_contract_eq_id",
    "GLCFaithfulContraction.extend_descended_coevaluation",
    "GLCFaithfulContraction.finite_projective_of_perfect_pairing",
    "GLCAffineFiniteProjective.contract",
    "GLCAffineFiniteProjective.contract_tmul",
    "GLCAffineFiniteProjective.exists_sum_tmul",
    "GLCAffineFiniteProjective.exists_finite_factorization",
    "GLCAffineFiniteProjective.finite_projective_of_contract_eq_id",
    "GLCAffinePairing.tensorCompare",
    "GLCAffinePairing.tensorCompare_tmul",
    "GLCAffinePairing.tensorCompare_symm_tmul",
    "GLCAffinePairing.extendPairing",
    "GLCAffinePairing.extendPairing_tmul",
    "GLCAffinePairing.bijective_extendPairing_iff",
    "GLCAffinePairing.normalize",
    "GLCAffinePairing.Compatible",
    "GLCAffinePairing.normalize_extendPairing",
    "GLCAffinePairing.compatible_extendPairing",
    "GLCAffinePairing.descendPairing",
    "GLCAffinePairing.extend_descendPairing",
    "GLCAffinePairing.descend_extendPairing",
    "GLCAffinePairing.bijective_descendPairing_iff",
    "GLCAffineCechTransition.LeftExtension",
    "GLCAffineCechTransition.leftTmul",
    "GLCAffineCechTransition.leftEquiv",
    "GLCAffineCechTransition.cechTransition",
    "GLCAffineCechTransition.cechTransition_apply",
    "GLCAffineCechTransition.leftEquiv_tmul",
    "GLCAffineCechTransition.cechTransition_unit",
    "GLCAffineCechTransition.cechTransition_diagonal_tmul",
    "GLCAffineOverlapSwap.ringSwap",
    "GLCAffineOverlapSwap.ringSwap_tmul",
    "GLCAffineOverlapSwap.extensionSwap",
    "GLCAffineOverlapSwap.extensionSwap_tmul",
    "GLCAffineOverlapSwap.extensionSwap_symm_tmul",
    "GLCAffineOverlapModule.RightRing",
    "GLCAffineOverlapModule.rightRing_algebraMap",
    "GLCAffineOverlapModule.RightModule",
    "GLCAffineOverlapModule.rightMap",
    "GLCAffineOverlapModule.rightMap_tmul",
    "GLCAffineOverlapModule.rightEquiv",
    "GLCAffineOverlapModule.rightEquiv_tmul",
    "GLCAffineOverlapModule.rightEquiv_symm_tmul",
    "GLCAffineOverlapScheme.cover",
    "GLCAffineOverlapScheme.first",
    "GLCAffineOverlapScheme.second",
    "GLCAffineOverlapScheme.isPullback",
    "GLCAffineOverlapScheme.overlapIso",
    "GLCAffineOverlapScheme.overlapIso_inv_fst",
    "GLCAffineOverlapScheme.overlapIso_inv_snd",
    "GLCAffineOverlapScheme.swap",
    "GLCAffineOverlapScheme.swap_first",
    "GLCAffineOverlapScheme.swap_second",
    "GLCAffineOverlapScheme.diagonal",
    "GLCAffineOverlapScheme.diagonal_compare",
    "GLCAffineOverlapScheme.action_first",
    "GLCAffineOverlapScheme.action_second",
    "GLCAmitsurOverlapRing.action",
    "GLCAmitsurOverlapRing.overlapModule",
    "GLCAmitsurOverlapRing.action_tmul_tmul",
    "GLCAmitsurOverlapRing.action_tmul",
    "GLCAmitsurOverlapRing.swapRing",
    "GLCAmitsurOverlapRing.swapRing_tmul",
    "GLCAmitsurOverlapRing.transition_action",
    "GLCAmitsurOverlapRing.semilinear",
    "GLCAmitsurOverlapRing.semilinear_apply",
    "GLCAmitsurOverlapRing.semilinear_involutive",
    "GLCAmitsurOverlapConverse.Overlap",
    "GLCAmitsurOverlapConverse.rho",
    "GLCAmitsurOverlapConverse.rho_apply",
    "GLCAmitsurOverlapConverse.inner_swap",
    "GLCAmitsurOverlapConverse.toCoaction",
    "GLCAmitsurOverlapConverse.ofCoaction",
    "GLCAmitsurOverlapConverse.toCoaction_ofCoaction_rho",
    "GLCAmitsurOverlapConverse.ofCoaction_toCoaction_map",
    "GLCAmitsurOverlapConverse.toCoaction_ofCoaction",
    "GLCAmitsurOverlapConverse.ofCoaction_toCoaction",
    "GLCAmitsurOverlapConverse.coactionEquiv",
    "GLCAmitsurOverlapConverse.overlap_involutive",
    "GLCAmitsurOverlapConverse.Overlap.map",
    "GLCAmitsurOverlapConverse.Overlap.left",
    "GLCAmitsurOverlapConverse.Overlap.right",
    "GLCAmitsurOverlapConverse.Overlap.diagonal",
    "GLCAmitsurOverlapConverse.Overlap.braid",
    "GLCAmitsurTriple.counit_rightScalar",
    "GLCAmitsurTriple.counit_transition",
    "GLCAmitsurTriple.swap",
    "GLCAmitsurTriple.inner",
    "GLCAmitsurTriple.swap_tmul",
    "GLCAmitsurTriple.inner_tmul",
    "GLCAmitsurTriple.swap_unit",
    "GLCAmitsurTriple.inner_swap_unit",
    "GLCAmitsurTriple.braid_unit",
    "GLCAmitsurTriple.middle",
    "GLCAmitsurTriple.last",
    "GLCAmitsurTriple.middle_tmul",
    "GLCAmitsurTriple.last_tmul",
    "GLCAmitsurTriple.swap_first",
    "GLCAmitsurTriple.swap_middle",
    "GLCAmitsurTriple.swap_last",
    "GLCAmitsurTriple.inner_first",
    "GLCAmitsurTriple.inner_middle",
    "GLCAmitsurTriple.inner_last",
    "GLCAmitsurTriple.braid_apply",
    "GLCAmitsurTriple.braid",
    "GLCAmitsurOverlap.rightScalar",
    "GLCAmitsurOverlap.rightScalar_tmul",
    "GLCAmitsurOverlap.rightScalar_one",
    "GLCAmitsurOverlap.rightScalar_mul",
    "GLCAmitsurOverlap.rightScalar_comm",
    "GLCAmitsurOverlap.absorb",
    "GLCAmitsurOverlap.absorb_tmul",
    "GLCAmitsurOverlap.absorb_rightScalar",
    "GLCAmitsurOverlap.absorb_unit",
    "GLCAmitsurOverlap.transition",
    "GLCAmitsurOverlap.transition_tmul",
    "GLCAmitsurOverlap.transition_unit",
    "GLCAmitsurOverlap.transition_left",
    "GLCAmitsurOverlap.transition_right",
    "GLCAmitsurOverlap.transition_rho",
    "GLCAmitsurOverlap.transition_involutive",
    "GLCAmitsurOverlap.overlapEquiv",
    "GLCAmitsurOverlap.overlapEquiv_apply",
    "GLCAmitsurOverlap.overlapEquiv_symm_apply",
    "GLCAmitsurRoundTrip.baseInclusion",
    "GLCAmitsurRoundTrip.baseEquiv",
    "GLCAmitsurRoundTrip.baseEquiv_val",
    "GLCAmitsurRoundTrip.roundTrip",
    "GLCAmitsurRoundTrip.Preserves",
    "GLCAmitsurRoundTrip.preserves_id",
    "GLCAmitsurRoundTrip.preserves_comp",
    "GLCAmitsurRoundTrip.mapInvariants",
    "GLCAmitsurRoundTrip.mapInvariants_val",
    "GLCAmitsurRoundTrip.mapInvariants_id",
    "GLCAmitsurRoundTrip.mapInvariants_comp",
    "GLCAmitsurRoundTrip.recover_natural",
    "GLCAmitsurRoundTrip.canonical_preserves",
    "GLCAmitsurRoundTrip.baseEquiv_natural",
    "GLCAmitsurEffective.canonical",
    "GLCAmitsurEffective.canonical_tmul",
    "GLCAmitsurEffective.equalizerBaseChange",
    "GLCAmitsurEffective.recover",
    "GLCAmitsurEffective.recover_tmul",
    "GLCAmitsurEffective.recover_compatible",
    "GLCAmitsurCoaction.counit",
    "GLCAmitsurCoaction.counit_tmul",
    "GLCAmitsurCoaction.Datum",
    "GLCAmitsurCoaction.Datum.rho",
    "GLCAmitsurCoaction.Datum.counit_rho",
    "GLCAmitsurCoaction.Datum.coassoc",
    "GLCAmitsurCoaction.splitEqualizer",
    "GLCAmitsurCoaction.invariants",
    "GLCAmitsurCoaction.contract_rho",
    "GLCAmitsurCoaction.contract_unit",
    "GLCAmitsurCoaction.rho_counit",
    "GLCAmitsurCoaction.splitEquiv",
    "GLCAmitsurCoaction.splitEquiv_apply",
    "GLCAmitsurCoaction.splitEquiv_symm_apply",
    "GLCAmitsurIso.extend",
    "GLCAmitsurIso.extend_toLinearMap",
    "GLCAmitsurIso.extend_tmul",
    "GLCAmitsurIso.extend_symm",
    "GLCAmitsurIso.compatible_extend",
    "GLCAmitsurIso.bijective_extend_iff",
    "GLCAmitsurIso.descend",
    "GLCAmitsurIso.extend_descend",
    "GLCAmitsurIso.extend_injective",
    "GLCAmitsurIso.compatible_iff_existsUnique",
    "GLCAmitsurIso.compatible_symm",
    "GLCAmitsurIso.descend_symm",
    "GLCAmitsurHom.extend",
    "GLCAmitsurHom.extend_tmul",
    "GLCAmitsurHom.extend_unit",
    "GLCAmitsurHom.Compatible",
    "GLCAmitsurHom.compatible_extend",
    "GLCAmitsurHom.descend",
    "GLCAmitsurHom.unit_descend",
    "GLCAmitsurHom.extend_descend",
    "GLCAmitsurHom.extend_injective",
    "GLCAmitsurHom.compatible_iff_existsUnique",
    "GLCAmitsurHom.faceZero_commutes",
    "GLCAmitsurHom.compatible_iff_faceOne",
    "GLCAmitsurHom.comparison",
    "GLCAmitsurModule.unit",
    "GLCAmitsurModule.faceZero",
    "GLCAmitsurModule.faceOne",
    "GLCAmitsurModule.delta",
    "GLCAmitsurModule.unit_apply",
    "GLCAmitsurModule.faceZero_apply",
    "GLCAmitsurModule.faceOne_tmul",
    "GLCAmitsurModule.delta_tmul",
    "GLCAmitsurModule.contract",
    "GLCAmitsurModule.contract_tmul",
    "GLCAmitsurModule.contract_unit",
    "GLCAmitsurModule.contract_delta",
    "GLCAmitsurModule.tensor_exact",
    "GLCAmitsurModule.exact",
    "GLCAmitsurModule.unit_injective",
    "GLCAmitsurModule.equalizer",
    "GLCAmitsur.delta",
    "GLCAmitsur.delta_apply",
    "GLCAmitsur.delta_algebraMap",
    "GLCAmitsur.contract",
    "GLCAmitsur.contract_tmul",
    "GLCAmitsur.contract_delta",
    "GLCAmitsur.tensor_exact",
    "GLCAmitsur.scalar_exact",
    "GLCAmitsur.scalar_injective",
    "GLCAmitsur.equalizer",
    "GLCAffineLineStalk.Stalk",
    "GLCAffineLineStalk.stalkFraction",
    "GLCAffineLineStalk.mapStalk",
    "GLCAffineLineStalk.mapStalk_toStalk",
    "GLCAffineLineStalk.mapStalk_fraction",
    "GLCAffineLineStalk.mapStalk_id",
    "GLCAffineLineStalk.mapStalk_comp",
    "GLCAffineLineStalk.frameStalkEquiv",
    "GLCAffineLineStalk.frameStalkEquiv_toStalk",
    "GLCAffineLineStalk.frameStalkEquiv_fraction",
    "GLCAffineLineStalk.frameStalkEquiv_naturality",
    "GLCAffineLineStalk.frameStalkEquiv_symm_one",
    "GLCAffineOperator.extendDerivation",
    "GLCAffineOperator.extendDerivation_algebraMap",
    "GLCAffineOperator.localizationDerivation_ext",
    "GLCAffineOperator.extendDerivation_unique",
    "GLCAffineOperator.AwayX",
    "GLCAffineOperator.derivAwayX",
    "GLCAffineOperator.derivAwayX_apply_polynomial",
    "GLCAffineOperator.derivAwayX_apply_X",
    "GLCAffineOperator.derivAwayX_apply_invX",
    "GLCAffineOperator.derivation_mul_commutator",
    "GLCAffineOperator.derivAwayX_commutator",
    "GLCAffineOperator.polynomial_commutator",
    "GLC1.Torus.tangentEquiv",
    "GLC1.Torus.tangentEquiv_add",
    "GLC1.Torus.tangentEquiv_neg",
    "GLC1.Torus.adjoint",
    "GLC1.Torus.adjoint_eq",
    "GLC1.Torus.IsInvariant",
    "GLC1.Torus.isInvariant_all",
    "GLC1.Torus.chevalley_eq_zero_iff",
    "GLC1.Torus.chevalley_changeBasis_iff",
    "GLC1.Torus.baseChangeCovector",
    "GLC1.Torus.baseChangeCovector_single",
    "GLC1.Torus.baseChangeCovector_id",
    "GLC1.Torus.baseChangeCovector_comp",
    "GLC1.Torus.baseChangeCovector_apply",
    "GLC1.Torus.baseChangeCovector_aeval",
    "GLC1.Torus.chevalley_baseChange",
    "GLC1.Torus.chevalley_baseChange_iff",
    "GLC1.Torus.restrictions_zero_iff",
    "GLC1.Torus.InChevalleyZeroFiber",
    "GLC1.Torus.chevalley_on_cover_iff",
    "GLC1.Torus.chevalley_on_cover_iff_all",
    "GLC1.Torus.TorusAction",
    "GLC1.Torus.TorusAction.transition",
    "GLC1.Torus.TorusAction.act_transition",
    "GLC1.Torus.TorusAction.transition_mul",
    "GLC1.Torus.TorusAction.transition_res",
    "GLC1.Torus.coadjoint",
    "GLC1.Torus.coadjoint_eq",
    "GLC1.Torus.TorusAction.coadjoint_transition",
    "GLC1.Torus.coordinatePresheaf",
    "GLC1.Torus.coordinateSheaf",
    "GLC1.Torus.coadjointFrame",
    "GLC1.Torus.restrictCovector",
    "GLC1.Torus.coadjointFrame_restrict",
    "GLC1.Torus.TorusAction.Matches",
    "GLC1.Torus.TorusAction.matches_iff",
    "GLC1.Torus.TorusAction.matches_iff_existsUnique",
    "GLC1.Torus.FramedCover",
    "GLC1.Torus.FramedCover.chart",
    "GLC1.Torus.FramedCover.toCharts",
    "GLC1.Torus.FramedCover.toCharts_injective",
    "GLC1.Torus.FramedCover.matches_iff_mem_range",
    "GLC1.Torus.FramedCover.matching",
    "GLC1.Torus.FramedCover.sectionEquiv",
    "GLC1.Torus.FramedCover.sectionEquiv_apply",
    "GLC1.Torus.FramedCover.changeCover",
    "GLC1.Torus.FramedCover.changeCover_sectionEquiv",
    "GLC1.Torus.FramedCover.glue_changeCover",
    "GLC1.Torus.FramedCover.changeCover_self",
    "GLC1.Torus.FramedCover.changeCover_trans",
    "GLC1.Torus.FramedCover.changeCover_refine",
    "GLC1.Torus.FramedCover.reframe",
    "GLC1.Torus.FramedCover.changeCover_reframe",
    "GLC1.Torus.FramedCover.ChartLift",
    "GLC1.Torus.FramedCover.ChartLift.identity",
    "GLC1.Torus.FramedCover.ChartLift.comp",
    "GLC1.Torus.FramedCover.ChartLift.local_eq",
    "GLC1.Torus.FramedCover.ChartLift.family",
    "GLC1.Torus.FramedCover.ChartLift.family_eq",
    "GLC1.Torus.FramedCover.ChartLift.restrict",
    "GLC1.Torus.FramedCover.ChartLift.restrict_apply",
    "GLC1.Torus.FramedCover.ChartLift.glue_restrict",
    "GLC1.Torus.FramedCover.ChartLift.restrict_independent",
    "GLC1.Torus.FramedCover.ChartLift.restrict_over_id",
    "GLC1.Torus.FramedCover.ChartLift.restrict_identity",
    "GLC1.Torus.FramedCover.ChartLift.restrict_comp",
    "GLC1.Torus.AffineLine.connection",
    "GLC1.Torus.AffineLine.connection_apply",
    "GLC1.Torus.AffineLine.connection_leibniz",
    "GLC1.Torus.AffineLine.contract_connection",
    "GLC1.Torus.AffineLine.contract_connection_away",
    "GLC1.Torus.AffineLine.connection_constant",
    "GLC1.Torus.AffineLine.horizontal_iff_derivative",
    "GLC1.Torus.AffineLine.horizontal_iff_constant",
    "GLC1.Torus.AffineLine.horizontalEval",
    "GLC1.Torus.AffineLine.eval_zero_iff",
    "GLC1.Torus.AffineLine.chevalley_at_iff",
    "GLC1.Torus.PuncturedLine.polynomial_injective",
    "GLC1.Torus.PuncturedLine.numerator_eq",
    "GLC1.Torus.PuncturedLine.evalAt",
    "GLC1.Torus.PuncturedLine.evalAt_polynomial",
    "GLC1.Torus.PuncturedLine.evalAt_invX",
    "GLC1.Torus.PuncturedLine.coordinateDerivative",
    "GLC1.Torus.PuncturedLine.eq_monomial",
    "GLC1.Torus.PuncturedLine.deriv_eq_zero_iff",
    "GLC1.Torus.PuncturedLine.horizontal_iff_constant",
    "GLC1.Torus.PuncturedLine.horizontalEval",
    "GLC1.Torus.PuncturedLine.eval_zero_iff",
    "GLC1.Torus.PuncturedLine.chevalley_at_iff",
    "GLC1.Torus.PuncturedLine.derivation_ext",
    "GLC1.Torus.PuncturedLine.kaehlerEquiv",
    "GLC1.Torus.PuncturedLine.kaehlerEquiv_D",
    "GLC1.Torus.PuncturedLine.kaehlerEquiv_symm",
    "GLC1.Torus.PuncturedLine.existsUnique_smul_dX",
    "GLC1.Torus.PuncturedLine.span_dX",
    "GLC1.Torus.PuncturedLine.D_eq_smul_dX",
    "GLC1.Torus.PuncturedLine.D_eq_zero_iff",
    "GLC1.Torus.PuncturedLine.D_invX",
    "GLC1.Torus.PuncturedLine.connection",
    "GLC1.Torus.PuncturedLine.connection_zero_iff",
    "GLC1.Torus.PuncturedLine.D_zero_iff_constant",
    "GLC1.Torus.PuncturedLine.chevalley_of_connection_eq_zero",
    "GLC1.Torus.PuncturedLine.logConnection",
    "GLC1.Torus.PuncturedLine.logConnection_apply",
    "GLC1.Torus.PuncturedLine.logConnection_leibniz",
    "GLC1.Torus.PuncturedLine.D_X_mul",
    "GLC1.Torus.PuncturedLine.logConnection_zero_iff",
    "GLC1.Torus.PuncturedLine.logConnection_invX",
    "GLC1.Torus.PuncturedLine.logConnection_constant_iff",
    "GLC1.Torus.PuncturedLine.logHorizontal_iff",
    "GLC1.Torus.PuncturedLine.ker_logConnection",
    "GLC1.Torus.PuncturedLine.logHorizontalEval",
    "GLC1.Torus.PuncturedLine.logHorizontalEval_apply",
    "GLC1.Torus.PuncturedLine.logHorizontalEval_symm",
    "GLC1.Torus.PuncturedLine.residueConnection",
    "GLC1.Torus.PuncturedLine.residueConnection_apply",
    "GLC1.Torus.PuncturedLine.residueConnection_leibniz",
    "GLC1.Torus.PuncturedLine.residueConnection_one",
    "GLC1.Torus.PuncturedLine.residue_zero_iff_euler",
    "GLC1.Torus.PuncturedLine.residue_zero_iff_numerator",
    "GLC1.Torus.PuncturedLine.residue_zero_iff_coeff",
    "GLC1.Torus.PuncturedLine.ker_residue_of_nonintegral",
    "GLC1.Torus.PuncturedLine.residue_monomial_iff",
    "GLC1.Torus.PuncturedLine.ker_residue_eq_bot_iff",
    "GLC1.Torus.PuncturedLine.ker_residue_half",
    "GLC1.Torus.PuncturedLine.logCoeff",
    "GLC1.Torus.PuncturedLine.half_monomial",
    "GLC1.Torus.PuncturedLine.halfPrimitive",
    "GLC1.Torus.PuncturedLine.halfPrimitive_spec",
    "GLC1.Torus.PuncturedLine.half_bijective",
    "GLC1.Torus.PuncturedLine.residue_logCoeff_monomial",
    "GLC1.Torus.PuncturedLine.residuePrimitive",
    "GLC1.Torus.PuncturedLine.residuePrimitive_spec",
    "GLC1.Torus.PuncturedLine.residue_bijective_of_nonintegral",
    "GLC1.Torus.PuncturedLine.residue_bijective_iff",
    "GLC1.coarse", "GLC1.coarseAdjunction", "GLC1.whittakerNormalization",
    "GLC1.UnitalAction.orbitFamily", "GLC1.UnitalAction.orbitUnit_naturality",
    "GLC1.UnitalAction.coarseNormalization", "GLC1.UnitalAction.ofMonoidal",
    "GLC1.orbitTensorIso_naturality",
    "GLC1.orbitTensorIso_spectral_naturality",
    "GLC1.orbitTensorIso_associativity",
    "GLC1.orbitTensorIso_left_unit",
    "GLC1.orbitTensorIso_right_unit",
    "GLC1.leftOrbit",
    "GLC1.leftOrbitUnit",
    "GLC1.leftOrbitTensorIso",
    "GLC1.leftOrbitTensorIso_spectral_naturality",
    "GLC1.leftOrbitTensorIso_associativity",
    "GLC1.leftOrbitTensorIso_left_unit",
    "GLC1.leftOrbitTensorIso_right_unit",
    "GLC1.leftCoarseNormalization",
    "GLCEndpoint.counit_isIso_of_unit",
    "GLCEndpoint.equivalenceOfUnit",
    "GLCEndpoint.spectralEquivalence",
    "GLC1.CompactLift.boundedLift",
    "GLC1.CompactLift.lift",
    "GLC1.CompactLift.comparison",
    "GLC1.CompactLift.boundedLiftIso",
    "GLCUnit.unit_isIso",
    "GLCUnit.spectralEquivalence",
    "GLCDetection.localizationTriangle",
    "GLCDetection.triangleMap",
    "GLCDetection.isIso_iff",
    "GLCDetection.isIso_iff_on_open",
    "GLC1.CompactExtension.restriction",
    "GLC1.CompactExtension.Extension",
    "GLC1.CompactExtension.chooseExtension",
    "GLC1.CompactExtension.restrictedComparison",
    "GLC1.CompactExtension.comparison",
    "GLC1.CompactExtension.comparison_restrict",
    "GLC1.CompactExtension.comparison_unique",
    "GLC1.CompactExtension.assemble",
    "GLCFoundations.linearHomComplex",
    "GLCFoundations.forget_linearHomComplex",
    "GLCFoundations.precompose",
    "GLCFoundations.postcompose",
    "GLCFoundations.precompose_id",
    "GLCFoundations.postcompose_id",
    "GLCFoundations.precompose_comp",
    "GLCFoundations.postcompose_comp",
    "GLCFoundations.precompose_postcompose",
    "GLCFoundations.mappingInTarget",
    "GLCFoundations.mappingBifunctor",
    "GLCFoundations.singleAt",
    "GLCFoundations.offDegree_eq_zero",
    "GLCFoundations.witness",
    "GLCFoundations.witness_not_zero",
    "GLCFoundations.witness_cycle_not_boundary",
    "GLCFoundations.unitComplex",
    "GLCFoundations.evalUnit",
    "GLCFoundations.evalUnit_bijective",
    "GLCFoundations.evalUnitIso",
    "GLCFoundations.mappingUnitNatIso",
    "GLCFoundations.quasiIso_mappingUnit_iff",
    "GLCFoundations.mappingUnit_inverts",
    "GLCFoundations.derivedMappingUnit",
    "GLCFoundations.derivedMappingUnit_fac",
    "GLCFoundations.derivedMappingUnitIso",
    "GLCFoundations.derivedMappingUnitIso_app",
    "GLCFoundations.mappingUnitHomologyNatIso",
    "GLCFoundations.mappingUnitLocalizedHomologyNatIso",
    "GLCFoundations.fieldMapping",
    "GLCFoundations.fieldMappingHomologyIso",
    "GLCFoundations.localizedFieldMappingHomologyIso",
    "GLCFoundations.fieldMapping_isZero_homology",
    "GLCFoundations.fieldMappingClass",
    "GLCFoundations.fieldMappingClass_ne_zero",
    "GLCFoundations.goodTruncationHomologyIso",
    "GLCFoundations.mappingChains",
    "GLCFoundations.simplicialMapping",
    "GLCFoundations.simplicialMappingNormalization",
    "GLCFoundations.simplicialMappingHomologyIso",
    "GLCFoundations.boundedFieldComplex",
    "GLCFoundations.boundedFieldSimplicialMapping",
    "GLCFoundations.boundedFieldSimplicialMappingNormalization",
    "GLCFoundations.boundedFieldSingle",
    "GLCFoundations.normalizedFieldMapping",
    "GLCFoundations.normalizedFieldMapping_isZero_H0",
    "GLCFoundations.normalizedFieldMappingH1Iso",
    "GLCFoundations.normalizedFieldMappingClass",
    "GLCFoundations.normalizedFieldMappingClass_ne_zero",
    "GLCFoundations.identityDisk",
    "GLCFoundations.identityDisk_goodTruncation_isZero",
    "GLCFoundations.identityDisk_brutalXZeroIso",
    "GLCFoundations.identityDisk_brutalXZero_not_isZero",
    "GLCFoundations.Moore.vertexClass",
    "GLCFoundations.Moore.vertexClass_surjective",
    "GLCFoundations.Moore.vertexClass_eq_iff",
    "GLCFoundations.Moore.vertexIso",
    "GLCFoundations.Moore.vertexIso_naturality",
    "GLCFoundations.Moore.vertexClass_naturality",
    "GLCFoundations.Moore.vertexClass_eq_iff_d",
    "GLCFoundations.mappingModule",
    "GLCFoundations.vertexHomEquiv",
    "GLCFoundations.vertexHomEquiv_naturality",
    "GLCFoundations.vertexHomEquiv_of_chainMap",
    "GLCFoundations.vertexClass_eq_iff_homotopy",
    "GLCFoundations.normalizedHomotopyEquiv",
    "GLCFoundations.normalizedHomotopyEquiv_vertex",
    "GLCFoundations.normalizedHomotopyEquiv_naturality",
    "GLCFoundations.normalizedHom",
    "GLCFoundations.mappingClass",
    "GLCFoundations.mappingClass_vertex",
    "GLCFoundations.normalizedHomotopyEquiv_mappingClass",
    "GLCFoundations.normalizedId",
    "GLCFoundations.normalizedComp",
    "GLCFoundations.normalizedHomotopyEquiv_id",
    "GLCFoundations.normalizedHomotopyEquiv_comp",
    "GLCFoundations.normalizedComp_mappingClass",
    "GLCFoundations.normalizedComp_vertex",
    "GLCFoundations.mappingClass_comp_congr",
    "GLCFoundations.normalizedId_comp",
    "GLCFoundations.normalizedComp_id",
    "GLCFoundations.normalizedComp_assoc",
    "GLCFoundations.normalizedComp_action",
    "GLCFoundations.MappingHZero",
    "GLCFoundations.MappingHZero.category",
    "GLCFoundations.MappingHZero.preadditive",
    "GLCFoundations.MappingHZero.linear",
    "GLCFoundations.MappingHZero.comparison",
    "GLCFoundations.MappingHZero.comparison_additive",
    "GLCFoundations.MappingHZero.comparison_linear",
    "GLCFoundations.MappingHZero.comparison_full",
    "GLCFoundations.MappingHZero.comparison_faithful",
    "GLCFoundations.MappingHZero.comparison_essSurj",
    "GLCFoundations.MappingHZero.comparison_isEquivalence",
    "GLCFoundations.MappingHZero.equivalence",
    "GLCFoundations.Moore.basedEdges",
    "GLCFoundations.Moore.edgeClass",
    "GLCFoundations.Moore.edgeClass_surjective",
    "GLCFoundations.Moore.edgeClass_eq_iff",
    "GLCFoundations.Moore.vertexClass_eq_iff_edge",
    "GLCFoundations.Moore.edgeClass_eq_iff_triangle",
    "GLCFoundations.Moore.mapBasedEdge",
    "GLCFoundations.Moore.edgeClass_naturality",
    "GLCFoundations.goodTruncationHomologyIso_naturality",
    "GLCFoundations.linearHomTargetShiftIso_naturality_target",
    "GLCFoundations.simplicialMappingHomologyIso_naturality",
    "GLCFoundations.normalizedShiftIso",
    "GLCFoundations.normalizedShiftIso_naturality",
    "GLCFoundations.normalizedShiftedHomEquiv",
    "GLCFoundations.normalizedShiftedHomEquiv_naturality",
    "GLCFoundations.basedEdgeShiftedHom",
    "GLCFoundations.basedEdgeShiftedHom_surjective",
    "GLCFoundations.basedEdgeShiftedHom_eq_iff",
    "GLCFoundations.basedEdgeShiftedHom_naturality",
    "GLCFoundations.homotopyShiftClass",
    "GLCFoundations.homotopyShiftClass_map",
    "GLCFoundations.homotopyShiftClassLinear",
    "GLCFoundations.mappingHomology",
    "GLCFoundations.normalizedPre",
    "GLCFoundations.normalizedPost",
    "GLCFoundations.normalizedShiftedHomEquiv_pre",
    "GLCFoundations.normalizedShiftedHomEquiv_post",
    "GLCFoundations.normalizedPre_id",
    "GLCFoundations.normalizedPost_id",
    "GLCFoundations.normalizedPre_comp",
    "GLCFoundations.normalizedPost_comp",
    "GLCFoundations.normalizedPre_post",
    "GLCFoundations.normalizedActions_map",
    "GLCFoundations.mappingClass_homotopy",
    "GLCFoundations.normalizedActionMap",
    "GLCFoundations.normalizedActions_homotopy",
    "GLCFoundations.normalizedActions_null_source",
    "GLCFoundations.normalizedActions_null_target",
    "GLCFoundations.normalizedActionsLinear",
    "GLCFoundations.normalizedActions",
    "GLCFoundations.normalizedActions_apply",
    "GLCFoundations.normalizedActions_mappingClass",
    "GLCFoundations.normalizedActions_id",
    "GLCFoundations.normalizedActions_comp",
    "GLCFoundations.normalizedHomologyBifunctor",
    "GLCFoundations.mappingClass_surjective",
    "GLCFoundations.normalizedActions_zero",
    "GLCFoundations.normalizedActions_edgeClass",
    "GLCFoundations.normalizedActions_edge_null",
    "GLCFoundations.gradedHomEquiv",
    "GLCFoundations.gradedHomEquiv_succ",
    "GLCFoundations.gradedHomEquiv_mappingClass",
    "GLCFoundations.normalizedProductOfEq",
    "GLCFoundations.normalizedProduct",
    "GLCFoundations.gradedHomEquiv_product_map",
    "GLCFoundations.normalizedProduct_ne_zero_iff",
    "GLCFoundations.exists_basedEdges_product_ne_zero",
    "GLCFoundations.normalizedProduct_assoc",
    "GLCFoundations.normalizedProduct_zero_zero",
    "GLCFoundations.normalizedProduct_zero_right",
    "GLCFoundations.normalizedProduct_zero_left",
    "GLCFoundations.normalizedProduct_id",
    "GLCFoundations.normalizedId_product",
    "GLCFoundations.fieldMappingSimplices",
    "GLCFoundations.fieldMapping_vertex_boundary",
    "GLCFoundations.fieldMappingEdgeScalar",
    "GLCFoundations.fieldMappingEdgeScalar_surjective",
    "GLCFoundations.fieldMappingEdgeScalar_eq_iff",
    "GLCFoundations.fieldMapping_exists_nonboundary_edge",
    "GLCFoundations.diskMappingSimplices",
    "GLCFoundations.diskMapping_normalization_isZero",
    "GLCFoundations.evalFreeMap",
    "GLCFoundations.evalFreeMap_closed",
    "GLCFoundations.freeMapCycleEquiv",
    "GLCFoundations.freeMap_homotopy_iff",
    "GLCFoundations.freeMapShort",
    "GLCFoundations.freeMapClass",
    "GLCFoundations.freeMapClass_surjective",
    "GLCFoundations.freeMapClass_eq_iff",
    "GLCFoundations.freeMapHomologyIso",
    "GLCFoundations.freeHomotopyEquiv",
    "GLCFoundations.freeHomotopyEquiv_map",
    "GLCFoundations.freeHomotopyLinearEquiv",
    "GLCFoundations.freeH0Generator",
    "GLCFoundations.freeHomotopyEquiv_homologyMap",
    "GLCFoundations.evalFreeDerived",
    "GLCFoundations.evalFreeDerived_map",
    "GLCFoundations.freeDerived_map_surjective",
    "GLCFoundations.freeDerivedHomEquiv",
    "GLCFoundations.evalFreeDerived_comp",
    "GLCFoundations.freeDerivedHomAddEquiv",
    "GLCFoundations.freeDerivedHomMappingAddEquiv",
    "GLCFoundations.freeShiftedDerivedHomAddEquiv",
    "GLCFoundations.freeShiftedDerivedHomAddEquiv_comp_map",
    "GLCFoundations.freeShiftedDerivedHomMappingAddEquiv",
    "GLCFoundations.freeShiftedDerivedHomMappingAddEquiv_comp_map",
    "GLCFoundations.negativeFieldDerivedMap",
    "GLCFoundations.negativeFieldDerivedMap_ne_zero",
    "GLCFoundations.negativeFieldDerivedMap_other_degree",
    "GLCFoundations.freeShiftedHom",
    "GLCFoundations.freeShiftedPost",
    "GLCFoundations.freeShiftedPost_comp",
    "GLCFoundations.freeShiftedPost_bijective_of_isIso",
    "GLCFoundations.isIso_iff_freeShiftedPost_bijective",
    "GLCFoundations.isZero_iff_freeShiftedHom_subsingleton",
    "GLCFoundations.exactColimitHomologyIso",
    "GLCFoundations.exactColimitHomologyIso_ι",
    "GLCFoundations.colimitHomologyIso",
    "GLCFoundations.colimitHomologyIso_ι",
    "GLCFoundations.colimitHomologyIso_naturality",
    "GLCFoundations.quasiIso_exactColimMap",
    "GLCFoundations.moduleCoproductHomologyIso",
    "GLCFoundations.moduleFilteredHomologyIso",
    "GLCFoundations.derivedMap_eq_zero_lift",
    "GLCFoundations.localizedCoproduct_hom_ext",
    "GLCFoundations.localizedCoproduct_exists_desc",
    "GLCFoundations.localizedCoproductIsColimit",
    "GLCFoundations.derivedQ_preservesCoproducts",
    "GLCFoundations.derived_hasCoproducts",
    "GLCFoundations.derivedHomology_preservesCoproducts",
    "GLCFoundations.freeDerivedCoyoneda",
    "GLCFoundations.freeDerivedCoyonedaIso",
    "GLCFoundations.freeDerivedCoyoneda_preservesCoproducts",
    "GLCFoundations.zeroDifferentialComplex",
    "GLCFoundations.zeroDifferentialHomologyIso",
    "GLCFoundations.fieldCohomologySection",
    "GLCFoundations.fieldCohomologySection_π",
    "GLCFoundations.fieldCohomologyModelMap",
    "GLCFoundations.fieldCohomologyModelMap_homologyMap",
    "GLCFoundations.fieldCohomologyModelMap_quasiIso",
    "GLCFoundations.fieldCyclesRetraction",
    "GLCFoundations.fieldCyclesRetraction_comp",
    "GLCFoundations.fieldCohomologyModelProjection",
    "GLCFoundations.fieldCohomologyModelMap_projection",
    "GLCFoundations.fieldCohomologyModelHomotopy",
    "GLCFoundations.fieldCohomologyModelHomotopyEquiv",
    "GLCFoundations.fieldAcyclicContraction",
    "GLCFoundations.fieldDerivedCohomologyModelIso",
    "GLCFoundations.BoundedFiniteFieldGrading",
    "GLCFoundations.boundedFiniteFieldGrading_congr",
    "GLCFoundations.boundedFiniteFieldCohomology",
    "GLCFoundations.fieldRankComplex",
    "GLCFoundations.fieldFinrank_bounded",
    "GLCFoundations.fieldRankComplex_bounded",
    "GLCFoundations.fieldRankComplexIso",
    "GLCFoundations.FieldPerfect",
    "GLCFoundations.fieldPerfect_iff_boundedCohomology",
    "GLCFoundations.fieldPerfect_iff_rankComplex",
    "GLCFoundations.fieldRankComplex_cohomology_finrank",
    "GLCFoundations.fieldRankComplex_iso_iff",
    "GLCFoundations.fieldRankComplex_perfect_iff",
    "GLCFoundations.fieldTerm",
    "GLCFoundations.fieldBasisLeg",
    "GLCFoundations.fieldBasisCofan",
    "GLCFoundations.fieldBasisCofanIsColimit",
    "GLCFoundations.fieldRankBasis_finite",
    "GLCFoundations.fieldBasisCofanDerivedIsColimit",
    "GLCFoundations.fieldDerivedBasisPresentation",
    "GLCFoundations.fieldDerived_hasBasisPresentation",
    "GLCFoundations.fieldPerfect_hasFiniteBasisPresentation",
    "GLCFoundations.addGroupDirectSumCofan",
    "GLCFoundations.addGroupDirectSumCofanIsColimit",
    "GLCFoundations.CoproductFiniteSupport",
    "GLCFoundations.coproductHomComparison",
    "GLCFoundations.coproductHomComparison_of",
    "GLCFoundations.coproductHomComparison_coordinate",
    "GLCFoundations.coproductHomComparison_injective",
    "GLCFoundations.coproductHomComparison_surjective_iff",
    "GLCFoundations.coproductHom_isColimit_iff_finiteSupport",
    "GLCFoundations.coproductCompact_iff_finiteSupport",
    "GLCFoundations.coproductFiniteSupport_of_retract",
    "GLCFoundations.coproductFiniteSupport_of_finiteCofan",
    "GLCFoundations.coproductFiniteSupport_factors_through_finite",
    "GLCFoundations.coproductFiniteSupport_retract_finite",
    "GLCFoundations.fieldTermDerivedShiftIso",
    "GLCFoundations.fieldTermDerived_preservesCoproducts",
    "GLCFoundations.fieldFiniteCofan_perfect",
    "GLCFoundations.fieldPerfect_of_retract",
    "GLCFoundations.fieldPerfect_finiteSupport",
    "GLCFoundations.fieldPerfect_of_finiteSupport",
    "GLCFoundations.fieldPerfect_iff_coproductCompact",
    "GLCFoundations.DgModel",
    "GLCFoundations.DgModel.StrictFunctor",
    "GLCFoundations.DgModel.restrict",
    "GLCFoundations.DgModel.restrictInclusion",
    "GLCFoundations.DgModel.restrictInclusion_map_isIso",
    "GLCFoundations.dgCochainComp",
    "GLCFoundations.cochainDgModel",
    "GLCFoundations.dgCochainComp_ofHom",
    "GLCFoundations.splitFieldDgModel",
    "GLCFoundations.splitFieldDgInclusion",
    "GLCFoundations.splitFieldDgInclusion_map_isIso",
    "GLCFoundations.splitFieldDgHom_d_eq_zero",
    "GLCFoundations.splitFieldDgObjectHomotopyEquiv",
    "GLCFoundations.splitFieldDgObjectHomotopyIso",
    "GLCFoundations.DgModel.ConeInclusions",
    "GLCFoundations.DgModel.ConeInclusions.recover",
    "GLCFoundations.DgModel.ConeInclusions.eq_zero",
    "GLCFoundations.mappingConeInclusions",
    "GLCFoundations.splitField_noConeInclusions",
    "GLCFoundations.splitField_ground_id_ne_zero",
    "GLCFoundations.splitField_identity_cone_test",
    "GLCFoundations.linearHomConeCoords",
    "GLCFoundations.linearHomCone_differential",
    "GLCFoundations.linearHomTargetConeIso",
    "GLCFoundations.linearHomTargetConeIso_apply",
    "GLCFoundations.linearHomTargetConeIso_inv_apply",
    "GLCFoundations.linearHomTargetConeIso_naturality_source",
    "GLCFoundations.linearHomCone_signed_test",
    "GLCFoundations.coneMap_fst",
    "GLCFoundations.coneMap_snd",
    "GLCFoundations.linearHomConeCoords_map",
    "GLCFoundations.postcompose_square",
    "GLCFoundations.linearHomTargetConeIso_naturality_target",
    "GLCFoundations.linearHomTargetConeIso_map_apply",
    "GLCFoundations.cochainConeFunctor",
    "GLCFoundations.linearHomTargetConeNatIso",
    "GLCFoundations.linearHomConeSquare_signed_test",
    "GLCFoundations.moduleConeCoords",
    "GLCFoundations.moduleConeCoords_d",
    "GLCFoundations.linearHomSourceConeCoords",
    "GLCFoundations.linearHomSourceCone_differential",
    "GLCFoundations.linearHomSourceConeIso",
    "GLCFoundations.linearHomSourceConeIso_apply",
    "GLCFoundations.linearHomSourceConeCoords_map",
    "GLCFoundations.precompose_square",
    "GLCFoundations.linearHomSourceConeIso_naturality_source",
    "GLCFoundations.linearHomSourceCone_signed_test",
    "GLCFoundations.linearHomSourceConeCoords_postcompose",
    "GLCFoundations.linearHomSourceConeIso_naturality_target",
    "GLCFoundations.precomposeArrow",
    "GLCFoundations.linearHomSourceConeNatIso",
    "GLCFoundations.linearHomSourceConeTarget_signed_test",
    "GLCFoundations.precompose_mixed_square",
    "GLCFoundations.precomposeArrowProd",
    "GLCFoundations.linearHomSourceConeIso_naturality_mixed",
    "GLCFoundations.linearHomSourceConeProdNatIso",
    "GLCFoundations.linearHomSourceConeMixed_signed_test",
    "GLCFoundations.quasiIso_iff_mappingCone_acyclic",
    "GLCFoundations.linearHomSourceConeHomologyIso",
    "GLCFoundations.linearHomSourceCone_exactAt_iff",
    "GLCFoundations.precompose_quasiIso_iff_linearHomSourceCone_acyclic",
    "GLCFoundations.linearHomSourceCone_not_exactAt_of_precompose_zero",
    "GLCFoundations.linearHomIdClass",
    "GLCFoundations.linearHomIdClass_eq_zero_iff",
    "GLCFoundations.linearHom_acyclic_of_contraction",
    "GLCFoundations.precompose_cone_quasiIso_iff_idClass_eq_zero",
    "GLCFoundations.forall_precompose_quasiIso_iff_cone_contractible",
    "GLCFoundations.forall_precompose_quasiIso_iff_precompose_cone",
    "GLCFoundations.linearHomIdClass_eq_zero_iff_hZero",
    "GLCFoundations.homotopyEquivOfIsIsoQuotientMap",
    "GLCFoundations.isIso_quotient_map_iff_homotopyEquivalences",
    "GLCFoundations.biprod_inl_homotopyEquivalence_of_contraction",
    "GLCFoundations.cone_contractible_iff_isIso_quotient_map",
    "GLCFoundations.precompose_cone_quasiIso_iff_isIso_quotient_map",
    "GLCFoundations.homotopyEquivOfPrecomposeConeQuasiIso",
    "GLCFoundations.homotopyEquivOfPrecomposeConeQuasiIso_hom",
    "GLCFoundations.forall_precompose_quasiIso_iff_homotopyEquivalences",
    "GLCFoundations.linearHomSourceConeSuspIso",
    "GLCFoundations.linearHomSourceConeSuspIso_triangle",
    "GLCFoundations.linearHomHZeroEquiv",
    "GLCFoundations.linearHomHZeroEquiv_precompose",
    "GLCFoundations.sourceConeBoundary",
    "GLCFoundations.sourceConeHomotopy_exact",
    "GLCFoundations.linearHomHZeroEquiv_map",
    "GLCFoundations.sourceConeBoundary_naturality",
    "GLCFoundations.sourceConeBoundary_triangle",
    "GLCFoundations.sourceConeBoundary_triangleh",
    "GLCFoundations.sourceConeBoundary_naturality_source",
    "GLCFoundations.sourceConeBoundary_naturality_mixed",
    "GLCFoundations.DgModel.CyclesZero",
    "GLCFoundations.DgModel.BoundaryRel",
    "GLCFoundations.DgModel.boundarySetoid",
    "GLCFoundations.DgModel.cycleId",
    "GLCFoundations.DgModel.cycleComp",
    "GLCFoundations.DgModel.cycleComp_boundary",
    "GLCFoundations.DgModel.HZero",
    "GLCFoundations.DgModel.hZeroObj",
    "GLCFoundations.DgModel.hZeroCategory",
    "GLCFoundations.DgModel.hZeroClass",
    "GLCFoundations.DgModel.hZeroClass_eq_iff",
    "GLCFoundations.DgModel.hZeroClass_id",
    "GLCFoundations.DgModel.hZeroClass_comp",
    "GLCFoundations.DgModel.StrictFunctor.hZero",
    "GLCFoundations.DgModel.StrictFunctor.IsQuasiEquivalence",
    "GLCFoundations.cochainCycleOfHom",
    "GLCFoundations.cochainHomOfCycle",
    "GLCFoundations.ofHom_cochainHomOfCycle",
    "GLCFoundations.cochainHomOfCycle_ofHom",
    "GLCFoundations.cochainBoundaryRel_iff_homotopy",
    "GLCFoundations.cochainHZeroClass_eq_iff_homotopy",
    "GLCFoundations.cochainHZeroComparison",
    "GLCFoundations.cochainHZeroComparison_isEquivalence",
    "GLCFoundations.cochainHZeroEquivalence",
    "GLCFoundations.splitFieldDgInclusion_isQuasiEquivalence",
    "GLCFoundations.zeroDifferentialHomologyIso_naturality",
    "GLCFoundations.zeroDifferential_isIso_of_quasiIso",
    "GLCFoundations.fieldQuasiIso_homotopyCategory_isIso",
    "GLCFoundations.fieldQuasiIsoHomotopyEquiv",
    "GLCFoundations.fieldQuasiIsoHomotopyEquiv_hom",
    "GLCFoundations.postcomposeHomotopy",
    "GLCFoundations.precomposeHomotopy",
    "GLCFoundations.postcomposeHomotopyEquiv",
    "GLCFoundations.precomposeHomotopyEquiv",
    "GLCFoundations.postcompose_field_quasiIso",
    "GLCFoundations.precompose_field_quasiIso",
    "GLCFoundations.mapping_field_quasiIso",
    "GLCFoundations.linearHomTargetShiftIso",
    "GLCFoundations.linearHomSourceShiftIso",
    "GLCFoundations.linearHomTargetShiftIso_hom_apply",
    "GLCFoundations.linearHomSourceShiftIso_hom_apply",
    "GLCFoundations.linearHomSourceShiftIso_naturality_target",
    "GLCFoundations.linearHomTargetShiftIso_naturality_source",
    "GLCFoundations.mappingInTarget_sourceShiftIso",
    "GLCFoundations.linearHomSourceShiftIso_one_id_component",
    "GLCFoundations.dgShiftHomMap",
    "GLCFoundations.dgShiftHomMap_apply",
    "GLCFoundations.dgShiftHomMap_ofHom",
    "GLCFoundations.cochainDgShift",
    "GLCFoundations.dgShiftHomMap_isIso",
    "GLCFoundations.cochainDgShift_isQuasiEquivalence",
    "GLCFoundations.dgShiftAddIso",
    "GLCFoundations.dgShiftAddIso_naturality",
    "GLCFoundations.dgShiftAddIso_inv_naturality",
    "GLCFoundations.dgShiftZeroIso",
    "GLCFoundations.dgShiftZeroIso_naturality",
    "GLCFoundations.dgShiftAddIsoOfEq",
    "GLCFoundations.dgShiftAddIso_assoc",
    "GLCFoundations.dgShiftAddIso_zero_add",
    "GLCFoundations.dgShiftAddIso_add_zero",
    "GLCFoundations.precompose_add",
    "GLCFoundations.postcompose_add",
    "GLCFoundations.precompose_zero",
    "GLCFoundations.postcompose_zero",
    "GLCFoundations.linearHomTargetBiprodIso",
    "GLCFoundations.linearHomTargetBiprodIso_hom_fst",
    "GLCFoundations.linearHomTargetBiprodIso_hom_snd",
    "GLCFoundations.linearHomTargetBiprodIso_inl_inv",
    "GLCFoundations.linearHomTargetBiprodIso_inr_inv",
    "GLCFoundations.linearHomSourceBiprodIso",
    "GLCFoundations.linearHomSourceBiprodIso_hom_fst",
    "GLCFoundations.linearHomSourceBiprodIso_hom_snd",
    "GLCFoundations.linearHomSourceBiprodIso_inl_inv",
    "GLCFoundations.linearHomSourceBiprodIso_inr_inv",
    "GLCFoundations.linearHomTargetBiprodIso_naturality_source",
    "GLCFoundations.linearHomSourceBiprodIso_naturality_target",
    "GLCFoundations.fieldHomotopyQuasiIso_le_isomorphisms",
    "GLCFoundations.dgRestrictionHZero_map_eq",
    "GLCFoundations.splitFieldHZeroEquivalence",
    "GLCFoundations.fieldQh_isEquivalence",
    "GLCFoundations.fieldDgHZeroDerivedEquivalence",
    "GLCFoundations.splitFieldHZeroDerivedEquivalence",
    "GLCFoundations.fieldChainToDgHZero",
    "GLCFoundations.fieldDgHZeroDerivedComparisonIso",
}
seen = {}
# Lean may wrap a long axiom report across several lines.
report = open(sys.argv[1]).read()
pattern = r"^'([^'\n]+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
for message in re.finditer(pattern, report, re.MULTILINE):
    name, _, deps = message.groups()
    if name in seen:
        sys.exit(f"Duplicate audit output: {name}")
    seen[name] = {d.strip() for d in (deps or "").split(",") if d.strip()}
if set(seen) != expected:
    sys.exit(f"Missing or unexpected audit output: {set(seen) ^ expected}")
for name, deps in seen.items():
    if deps - allowed:
        sys.exit(f"{name}: unexpected axioms {deps - allowed}")
PY
