/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveCoverDegree
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistIntegralCoverDual
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleOddCoverCompactTrace
import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierOddDegreeRetract

/-! Top compact cohomology of the actual additive-character sheaf on
an integral finite étale chart of a geometric curve. Scalar detection
follows from the odd trace and the degree calculation on the cover. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open scoped Classical
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] finiteCoverNormalization_open

variable {S : Type} [Field S] [Finite S] [CharP S 2]

/-- The sheet diagonal and trace split off constant coefficients when the sheet count is one in the coefficient field. -/
def oddScalarRetract {Y : Scheme.{0}} (V : Y.Etale) [IsFinite V.hom]
    {T : Y.Etale} {I : Type} [Fintype I] (sur : Function.Surjective T.hom)
    (sheet : I → (T ⟶ V)) (enum : enumeratesCoverSheets V sheet) (card : (Fintype.card I : S)=1) :
    Retract ((constantSheaf Y.smallEtaleTopology (ModuleCat S)).obj (ModuleCat.of S S)) (coverPermutationSheaf S V) := by
  let L := (constantSheaf Y.smallEtaleTopology (ModuleCat S)).obj (ModuleCat.of S S)
  let e := permutationDirectImageIso S V sur sheet enum
  refine ⟨finiteCoverModuleDiagonal V L ≫ e.inv,e.hom ≫ finiteCoverModuleTrace V sheet sur enum L,?_⟩
  rw [Category.assoc,Iso.inv_hom_id_assoc,finiteCoverModuleDiagonal_trace,←Nat.cast_smul_eq_nsmul S,card,one_smul]

omit [CharP S 2] in
/-- A retract onto the constant sheaf detects degree-two classes if its
source and target compact groups both have the coefficient field's cardinality. -/
theorem compactTopDetected_of_fieldRetract {U X : Scheme.{0}} (i : U ⟶ X) [IsOpenImmersion i]
    (P : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (r : Retract ((constantSheaf U.smallEtaleTopology (ModuleCat S)).obj (ModuleCat.of S S)) P)
    (d : compactCohomology i P 2 ≃+ S)
    (ds : compactCohomology i ((constantSheaf U.smallEtaleTopology (ModuleCat S)).obj (ModuleCat.of S S)) 2 ≃+ S) :
    compactTopDetected i P := by
  let L := (constantSheaf U.smallEtaleTopology (ModuleCat S)).obj (ModuleCat.of S S)
  let tr := compactEvaluation i r.r 2
  have surj : Function.Surjective tr := fun x ↦ ⟨compactEvaluation i r.i 2 x,by
    change compactEvaluation i r.r 2 (compactEvaluation i r.i 2 x)=x
    rw [←compactEvaluation_comp_apply,r.retract,compactEvaluation_id_apply]⟩
  have : Finite (moduleCohomology ((extensionByZero i S).obj P) 2) := Finite.of_equiv S d.symm.toEquiv
  have : Finite (moduleCohomology ((extensionByZero i S).obj L) 2) := Finite.of_equiv S ds.symm.toEquiv
  have inj := (surj.bijective_of_nat_card_le (by
    change Nat.card (compactCohomology i P 2)≤Nat.card (compactCohomology i L 2)
    rw [Nat.card_congr d.toEquiv,Nat.card_congr ds.toEquiv])).injective
  intro x vanish
  exact inj ((vanish r.r).trans tr.map_zero.symm)

variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] (D : K[X]) (nz : D≠0)
include nz
local notation "c" => parameterCompactification K D
variable {Y : Scheme.{0}} [IsIntegral Y] (h : Y ⟶ parameterOpen D) [IsFinite h] [Etale h]
local notation "J" => (h ≫ (c).j).toNormalization
local notation "L" => (constantSheaf Y.smallEtaleTopology (ModuleCat.{0} S)).obj (ModuleCat.of S S)

/-- The odd finite étale sheet sum detects every top compact class of
the permutation sheaf on the actual base curve. -/
theorem integralParameterCurve_permutationDetected (V : Y.Etale) [IsFinite V.hom] [IsIntegral V.left]
    {T : Y.Etale} {I : Type} [Fintype I] (sur : Function.Surjective T.hom)
    (sheet : I → (T ⟶ V)) (enum : enumeratesCoverSheets V sheet) (card : (Fintype.card I : S)=1) :
    compactTopDetected J (coverPermutationSheaf S V) := by
  let P := coverPermutationSheaf S V
  let d := integralParameterCurve_permutationBinaryFieldDegree D nz h V sur sheet enum S
  let ds := integralParameterCurve_compactBinaryFieldDegree D nz h S
  let r := oddScalarRetract V sur sheet enum card
  exact compactTopDetected_of_fieldRetract J P r d ds

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [IsDomain A] [Algebra k A]
  (r : A) (ψ : AddChar k S)
local notation "et" => (finiteEtale_fibre k A r).1
local notation "Z" => siteObject k r et
local notation "F" => characterSheaf r et ψ

omit nz in
/-- When the number of sheets is one in the coefficient field, the actual character sheaf is a retract of the permutation sheaf. -/
def binaryFieldCharacterRetract (card : (Fintype.card k : S)=1) :
    Retract F (coverPermutationSheaf S Z) := by
  let norm := normEnd r et ψ
  have idem : norm ≫ norm=norm := by rw [normEnd_square,←Nat.cast_smul_eq_nsmul S,card,one_smul]
  have split : image.ι norm ≫ factorThruImage norm=𝟙 _ := by
    apply (cancel_epi (factorThruImage norm)).mp
    apply (cancel_mono (image.ι norm)).mp
    simpa only [Category.assoc,image.fac,image.fac_assoc,Category.id_comp] using idem
  exact (⟨image.ι norm,factorThruImage norm,split⟩ : Retract (image norm) _).map (presheafToSheaf _ _)

variable (g : Spec (.of A) ⟶ parameterOpen D) [IsFinite g] [Etale g]
local notation "j" => (g ≫ (c).j).toNormalization

/-- Excision on an integral finite étale curve chart, using the actual
compact cohomology of its character sheaf. Ordinary scalar duals detect
the top group when the additive cover is geometrically integral. -/
theorem topTwistCurve_compactSecond_of_ordinaryDual [IsDomain (Cover k r)] (odd : ringChar k≠2)
    (dual : ∀ a : F ⟶ (constantSheaf (Spec (.of A)).smallEtaleTopology (ModuleCat S)).obj (ModuleCat.of S S), a=0) :
    Subsingleton (compactCohomology j F 2) := by
  let : Algebra (ZMod 2) S := ZMod.algebra _ _
  have parity : (Fintype.card k : ZMod 2)=1 :=
    (ZMod.natCast_mod (Fintype.card k) 2).symm.trans (by rw [FiniteField.odd_card_of_char_ne_two odd]; rfl)
  have card : (Fintype.card k : S)=1 := by
    simpa only [map_natCast,map_one] using congrArg (algebraMap (ZMod 2) S) parity
  obtain ⟨b⟩ := (finiteEtale_fibre k A r).2
  let : Module.Finite A (Cover k r) := Module.Finite.of_basis b
  have : IsFinite (Z).hom := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A (Cover k r)))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsIntegral (Z).left := inferInstanceAs (IsIntegral (Spec (.of (Cover k r))))
  obtain ⟨T,_,sur,sheet,enum⟩ := finiteEtaleBasisSheets et b
  have d := compactTopDetected_retract j (binaryFieldCharacterRetract r ψ card)
    (integralParameterCurve_permutationDetected D nz g Z sur sheet enum (by simpa using card))
  apply subsingleton_of_forall_eq 0
  intro x
  apply d x
  intro a
  rw [dual a]
  simpa only [zero_smul,Limits.zero_comp,map_zero] using
    (compactEvaluation_scalar j (0 : F ⟶ (constantSheaf (Spec (.of A)).smallEtaleTopology
      (ModuleCat S)).obj (ModuleCat.of S S)) (0:S) 2 x).symm

/-- On every integral geometric additive torsor over a curve with a finite
étale parameter, the actual nontrivial character sheaf has zero second
compactly supported cohomology, for any finite characteristic-two field. -/
theorem topTwistCurve_character_compactSecond [IsDomain (Cover k r)] (odd : ringChar k≠2) (nt : ψ≠1) :
    Subsingleton (compactCohomology j F 2) :=
  topTwistCurve_compactSecond_of_ordinaryDual D nz r ψ g odd
    (topTwistIntegralCover_toConstant_zero r et ψ nt _)

end DimensionGrowth
