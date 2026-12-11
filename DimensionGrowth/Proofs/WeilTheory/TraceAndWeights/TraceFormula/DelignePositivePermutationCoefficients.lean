/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticOrderLimit
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneOrderPermutationTower
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneOrderPermutationTower
public import Mathlib.CategoryTheory.Filtered.Final

/-! Compute the geometric permutation tower at positive precision
by applying a single functor to the actual arithmetic coefficient tower. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist EllipticArtinSchreier BettiPhaseGraph EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Index the quotients by the positive exponent of the dyadic ideal. -/
def positivePrecision : ℕᵒᵖ ⥤ ℕᵒᵖ := (show Monotone Nat.succ from fun _ _ h ↦ Nat.succ_le_succ h).functor.op

instance positivePrecision_initial : positivePrecision.Initial := by
  let inc : Monotone Nat.succ := fun _ _ h ↦ Nat.succ_le_succ h
  have : inc.functor.Final := inc.final_functor_iff.mpr fun n ↦ ⟨n,Nat.le_succ n⟩
  exact inferInstanceAs inc.functor.op.Initial

section Sheets
variable {Λ : Type} [CommRing Λ]

def sheetsWithValues (M : ModuleCat.{0} Λ) : Type ⥤ ModuleCat.{0} Λ where
  obj I := ModuleCat.of Λ (I →₀ M)
  map u := ModuleCat.ofHom (Finsupp.lmapDomain M Λ u)
  map_id _ := ModuleCat.hom_ext (Finsupp.lmapDomain_id _ _)
  map_comp f g := ModuleCat.hom_ext (Finsupp.lmapDomain_comp M Λ (⇑f) (⇑g))

def changeValues {M N : ModuleCat.{0} Λ} (f : M ⟶ N) : sheetsWithValues M ⟶ sheetsWithValues N where
  app I := ModuleCat.ofHom (Finsupp.mapRange.linearMap (α := I) f.hom)
  naturality _ _ u := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (Finsupp.mapDomain_mapRange u x f f.hom.map_zero f.hom.map_add).symm)

variable {X : Scheme.{0}} (V : X.Etale)
local notation "Y" => shrinkYoneda.{0}.obj V
local notation "J" => X.smallEtaleTopology
local notation "sh" Λ:arg => presheafToSheaf (J) (ModuleCat.{0} Λ)

/-- The coefficient value on a sheet may be an arbitrary module over a
fixed ring. The restriction maps push each basis sheet along pullback. -/
def permutationValuePresheaf : ModuleCat.{0} Λ ⥤ X.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ where
  obj M := (Y) ⋙ sheetsWithValues M
  map f := Functor.whiskerLeft (Y) (changeValues f)
  map_id M := by
    apply NatTrans.ext
    funext W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Finsupp.ext fun _ ↦ rfl
  map_comp f g := by
    apply NatTrans.ext
    funext W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Finsupp.ext fun _ ↦ rfl

def permutationValueSheaf : ModuleCat.{0} Λ ⥤ EtaleLinearHom.ModSheaf X Λ :=
  permutationValuePresheaf V ⋙ (sh Λ)

/-- Moving the sheet commutes with changing its coefficient. -/
def permutationValueDeck (d : V ⟶ V) : permutationValueSheaf (Λ := Λ) V ⟶ permutationValueSheaf V :=
  Functor.whiskerRight (show permutationValuePresheaf (Λ := Λ) V ⟶ permutationValuePresheaf V from {
    app := fun M ↦ Functor.whiskerRight (shrinkYoneda.map d) (sheetsWithValues M)
    naturality := fun _ _ f ↦ NatTrans.ext (by
      funext W
      exact ((changeValues f).naturality ((shrinkYoneda.map d).app W)).symm) }) (sh Λ)

variable {B : Type} [CommRing B] (q : Λ →+* B)
local notation "res" => ModuleCat.restrictScalars.{0} q
local notation "level" => (res).obj (ModuleCat.of B B)
local notation "P" => (freeSections B X).obj V

private def residuePresheafIso : (permutationValuePresheaf V).obj (level) ≅ (P) ⋙ (res) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- At a residue ring this gives the usual free permutation sheaf,
with the scalars restricted back to the original coefficient ring. -/
@[no_expose] def permutationValueResidueIso :
    (permutationValueSheaf V).obj (level) ≅ (restrictCoeff X q).obj ((sh B).obj (P)) :=
  (sh Λ).mapIso (residuePresheafIso V q) ≪≫
    (sheafComposeNatIso (J) (res) (sheafificationAdjunction _ _) (sheafificationAdjunction _ _)).app (P)

theorem permutationValueResidueIso_unit (W : X.Etaleᵒᵖ) (x : ((P).obj W)) :
    (permutationValueResidueIso V q).hom.hom.app W
      ((toSheafify (J) ((permutationValuePresheaf V).obj (level))).app W x) = (toSheafify (J) (P)).app W x := by
  let e := residuePresheafIso V q
  have fac := NatTrans.congr_app (toSheafify_naturality (J) e.hom) W
  have comp := NatTrans.congr_app (sheafComposeIso_hom_fac (J) (res) (P)) W
  exact (congrArg ((sheafifyComposeIso (J) (res) (P)).hom.app W)
    (ConcreteCategory.congr_hom fac.symm x)).trans (ConcreteCategory.congr_hom comp x)

/-- At every precision the same endomorphism acts on the original
represented permutation sheaf. -/
theorem permutationValueResidueIso_deck (d : V ⟶ V) :
    (permutationValueDeck V d).app (level) ≫ (permutationValueResidueIso V q).hom =
      (permutationValueResidueIso V q).hom ≫ (restrictCoeff X q).map ((sh B).map ((freeSections B X).map d)) := by
  let e := (sheafComposeNatIso (J) (res) (sheafificationAdjunction _ _) (sheafificationAdjunction _ _))
  let a := Functor.whiskerRight (shrinkYoneda.map d) (sheetsWithValues (level))
  let b := (freeSections B X).map d
  let θ := (residuePresheafIso V q).hom
  have comm : a ≫ θ = θ ≫ Functor.whiskerRight b (res) := by
    apply NatTrans.ext
    funext W
    rfl
  change (sh Λ).map a ≫ (sh Λ).map θ ≫ e.hom.app _ = ((sh Λ).map θ ≫ e.hom.app _) ≫ _
  rw [← Category.assoc,← Functor.map_comp,comm,Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg ((sh Λ).map θ ≫ ·) (e.hom.naturality b)
end Sheets

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] {A : Type} [CommRing A] [Nontrivial A] [Algebra L A] (r : A)
local notation "S" => Spec (.of A)
local notation "O" => ↥(characterOrder ι ψ)
local notation "J" => (S).smallEtaleTopology
local notation "ideal₂" => Ideal.span ({(2 : O)} : Set (O))
local notation "q" n:arg => Ideal.Quotient.mk ((ideal₂)^n)
local notation "red" n:arg => Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := (ideal₂)) (Nat.le_succ n))
local notation "et" => (finiteEtale_fibre L A r).1
local notation "V" => siteObject L r (et)
local notation "values" => permutationValueSheaf (Λ := (O)) (V)
local notation "P" => orderPermutationDiagram ι ψ L r
local notation "lev" n:arg => characterOrderLevel ι ψ n

/-- The positive geometric permutation tower has its original reduction
maps when written as the sheaf of sheets with coefficients in each quotient. -/
def positivePermutationValuesIso :
    positiveOrderQuotients ι ψ ⋙ (values) ≅ positivePrecision ⋙ (P) := by
  let e (n : ℕ) := permutationValueResidueIso (V) (q (n+1))
  let a : positiveOrderQuotients ι ψ ⋙ (values) ⟶ positivePrecision ⋙ (P) :=
    NatTrans.ofOpSequence (fun n ↦ (e n).hom) (by
      intro n
      let h := (homOfLE (Nat.le_succ n)).op
      have step : positivePrecision.map h = (homOfLE (Nat.le_succ (n+1))).op := rfl
      simp only [Functor.comp_map,positiveOrderQuotients,Functor.ofOpSequence_map_homOfLE_succ,
        show positivePrecision.map (homOfLE (Nat.le_succ n)).op = _ from step,orderPermutationDiagram]
      apply Sheaf.hom_ext
      apply sheafify_hom_ext (J) _ _ (((P).obj ⟨n+1⟩).property)
      apply NatTrans.ext
      funext W
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let u := ModuleCat.ofHom (Ideal.Quotient.factorₐ (O)
        (Ideal.pow_le_pow_right (I := (ideal₂)) (Nat.le_succ (n+1)))).toLinearMap
      let d := (permutationValuePresheaf (V)).map u
      have left := ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_naturality (J) d) W) x
      have right := ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_sheafifyLift (J)
        (changeFreeSections (red (n+1)) (V) ≫ Functor.whiskerRight
          (toSheafify (J) ((freeSections (lev (n+1)) (S)).obj (V))) (ModuleCat.restrictScalars (red (n+1))))
        (((restrictCoeff (S) (red (n+1))).obj (permutationSheaf r (et) (lev (n+1)))).property)) W) x
      exact (congrArg ((e n).hom.hom.app W) left.symm).trans
        ((permutationValueResidueIso_unit (V) (q (n+1)) W _).trans (right.symm.trans
          (congrArg ((changeDeckPermutationSheaf (red (n+1)) r (et)).hom.app W)
            (permutationValueResidueIso_unit (V) (q (n+2)) W x).symm))))
  have (n : ℕᵒᵖ) : IsIso (a.app n) := (e n.unop).isIso_hom
  let := NatIso.isIso_of_isIso_app a
  exact asIso a

/-- The positive permutation sheaves use exactly the scalar extension of the
arithmetic cyclic coefficients, including the maps between their precisions. -/
def arithmeticPermutationValuesIso :
    positivePrecision ⋙ (P) ≅ EtaleSpecialization.coefficientTower 2 ⋙
      ModuleCat.extendScalars.{0,0,0} (algebraMap ℤ_[2] (O)) ⋙ (values) :=
  (positivePermutationValuesIso ι ψ L r).symm ≪≫ Functor.isoWhiskerRight (arithmeticCoefficientOrderIso ι ψ) (values)

variable {F : Type} [Field F] {f : Spec (.of A) ⟶ Spec (.of F)} (C : TauCeti.Compactification f) (i : ℕ)
local notation "arith" => EtaleSpecialization.coefficientTower 2 ⋙
  ModuleCat.extendScalars.{0,0,0} (algebraMap ℤ_[2] (O)) ⋙ (values)
attribute [local instance] HasDerivedCategory.standard
local notation "H" => orderCompactRealization ι ψ C i

private def reindexCompactDiagram {D G T : Type*} [Category* D] [Category* G] [Category* T]
    [HasLimitsOfShape ℕᵒᵖ G] (u : ℕᵒᵖ ⥤ ℕᵒᵖ) [u.Initial] (h : D ⥤ G) (v : G ⥤ T) :
    (Functor.whiskeringLeft ℕᵒᵖ ℕᵒᵖ D).obj u ⋙ (Functor.whiskeringRight ℕᵒᵖ D G).obj h ⋙ lim ⋙ v ≅
      (Functor.whiskeringRight ℕᵒᵖ D G).obj h ⋙ lim ⋙ v :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft ((Functor.whiskeringRight ℕᵒᵖ D G).obj h)
    (Functor.Initial.limIso (E := G) u)) v

/-- Initial reindexing preserves compact cohomology naturally for all
maps of the integral coefficient systems. -/
@[no_expose] def orderCompactReindexIso (u : ℕᵒᵖ ⥤ ℕᵒᵖ) [u.Initial] :
    (Functor.whiskeringLeft _ _ _).obj u ⋙ (H) ≅ (H) := by
  let G := EndpointOrthogonality.liftedSingle (O) (S) ⋙ Stacks.EtaleCohomology.compactlySupportedCohomologyGroup.{0,0} F f
    (EndpointOrthogonality.stacksCompactification C) (O) (i : ℤ)
  let E := ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)
  letI : HasLimitsOfShape ℕᵒᵖ (ModuleCat.{1} (O)) :=
    (ModuleCat.hasLimitsOfSize.{0,0,1,0} (R := (O))).has_limits_of_shape ℕᵒᵖ
  exact reindexCompactDiagram u G E

/-- Both compact permutation modules now start with the arithmetic cyclic
coefficients. An arbitrary fixed twist includes the quadratic permutation
sheaf on the unit chart. -/
@[no_expose] def arithmeticPermutationCompactIso (twist : ModSheaf (S) (O) ⥤ ModSheaf (S) (O)) :
    (H).obj ((P) ⋙ twist) ≅ (H).obj ((arith) ⋙ twist) :=
  ((orderCompactReindexIso ι ψ C i positivePrecision).app ((P) ⋙ twist)).symm ≪≫
    (H).mapIso (Functor.isoWhiskerRight (arithmeticPermutationValuesIso ι ψ L r) twist)

/-- Transporting a split projector to an isomorphic ambient compact group
preserves its image dimension. -/
theorem compactProjectorRank_transport {K : Type} [Field K] {M N W : ModuleCat.{1} K} (s : Retract M N) (e : N ≅ W) :
    let t := s.trans (Retract.ofIso e)
    Module.finrank K (LinearMap.range (s.r ≫ s.i).hom) = Module.finrank K (LinearMap.range (t.r ≫ t.i).hom) := by
  intro t
  have rank {W₀ : ModuleCat.{1} K} (a : Retract M W₀) :
      Module.finrank K (LinearMap.range (a.r ≫ a.i).hom) = Module.finrank K M := by
    change Module.finrank K (LinearMap.range (a.i.hom.comp a.r.hom)) = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective a.r).mp inferInstance))]
    exact LinearMap.finrank_range_of_inj ((ModuleCat.mono_iff_injective a.i).mp inferInstance)
  exact (rank s).trans (rank t).symm

end DimensionGrowth.Deligne
