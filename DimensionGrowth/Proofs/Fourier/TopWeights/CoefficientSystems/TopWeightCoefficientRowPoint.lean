/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactRowPoint
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleFrobeniusCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTowerArithmeticRank
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSheafCohomologyLinear
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseSheafRestrictScalarsNaturality

/-! The point comparison with the original coefficient algebra, including
the action of every coefficient before taking any inverse limit. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable (A : Type) [CommRing A] (X : Scheme.{0})

/-- Étale modules killed by a power of two, with their full coefficient action. -/
@[expose] def dyadicTorsionModules : ObjectProperty (EtaleModules.{0,0} A X) :=
  fun F ↦ ∃ n : ℕ, 2^n • 𝟙 F = 0

variable {A X} (ρ : ℤ_[2] →+* A) {E Ω : Type} [Field E] [Fintype E] [Field Ω] [IsAlgClosed Ω] [Algebra E Ω]
    [IsNoetherian X] (f : X ⟶ Spec (.of E)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (J : CompactificationOf (Over.mk f)) (p a : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^a)
local notation "P" => Spec (.of E)
local notation "J₀" => CompactificationOf.ofProper (𝟙 (P))
local notation "H₀" S:arg => compactSupportSheafCohomology S (𝟙 (P)) (J₀) Ω 0
local notation "φ₀" S:arg => compactSupportSheafFrobenius S (𝟙 (P)) (J₀) Ω p a card 0
local notation "R" S:arg i:arg => lowerShriekHomology S f J (i:ℤ)
local notation "H" S:arg i:arg => compactSupportSheafCohomology S f J Ω (i:ℤ)
local notation "φ" S:arg i:arg => compactSupportSheafFrobenius S f J Ω p a card (i:ℤ)
local notation "w" => Functor.whiskerLeft
local notation "U" => (dyadicTorsionModules A X).ι
local notation "Q" => (dyadicTorsionModules A X).FullSubcategory
local notation "res" => ModuleCat.restrictScalars.{1} ρ
local notation "rSh" Y:arg => etaleModuleRestrictScalars ρ Y

private theorem liftRowIso {C : Type*} [Category* C] (F G : C ⥤ ModuleCat.{1} A)
    (u : F ⟶ F) (v : G ⟶ G) (e : F ⋙ (res) ≅ G ⋙ (res))
    (scalar : ∀ (M : C) (c : A), ∃ h : M ⟶ M,
      F.map h = c • 𝟙 (F.obj M) ∧ G.map h = c • 𝟙 (G.obj M))
    (comm : Functor.whiskerRight u (res) ≫ e.hom = e.hom ≫ Functor.whiskerRight v (res)) :
    ∃ cmp : F ≅ G, u ≫ cmp.hom = cmp.hom ≫ v := by
  let component (M : C) : F.obj M ≃ₗ[A] G.obj M :=
    { (e.app M).toLinearEquiv.toAddEquiv with
      map_smul' := fun c x ↦ by
        obtain ⟨h,hF,hG⟩ := scalar M c
        have eq := ConcreteCategory.congr_hom (e.hom.naturality h) x
        change e.hom.app M (F.map h x) = G.map h (e.hom.app M x) at eq
        rw [hF,hG] at eq
        exact eq }
  let cmp : F ≅ G := NatIso.ofComponents (fun M ↦ (component M).toModuleIso) (fun {M N} h ↦ by
    ext x
    exact ConcreteCategory.congr_hom (e.hom.naturality h) x)
  refine ⟨cmp,NatTrans.ext (funext fun M ↦ ?_)⟩
  ext x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app comm M) x

private def conjugate {C : Type*} [Category* C] {X Y : C} (u : X ⟶ X) (v : Y ⟶ Y) : Prop :=
  ∃ e : X ≅ Y, u ≫ e.hom = e.hom ≫ v

private theorem conjugate_trans {C : Type*} [Category* C] {X Y Z : C} {u : X ⟶ X}
    {v : Y ⟶ Y} {z : Z ⟶ Z} (h : conjugate u v) (h' : conjugate v z) : conjugate u z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨e',he'⟩ := h'
  exact ⟨e ≪≫ e',comm_comp_of_comm he he'⟩

private theorem conjugate_symm {C : Type*} [Category* C] {X Y : C} {u : X ⟶ X}
    {v : Y ⟶ Y} (h : conjugate u v) : conjugate v u := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm,comp_inv_eq_inv_comp_of_hom_comm e e _ _ he⟩

private theorem conjugate_precomp {B C D : Type*} [Category* B] [Category* C] [Category* D]
    (L : B ⥤ C) {F G : C ⥤ D} {u : F ⟶ F} {v : G ⟶ G} (h : conjugate u v) :
    conjugate (Functor.whiskerLeft L u) (Functor.whiskerLeft L v) := by
  obtain ⟨e,he⟩ := h
  exact ⟨Functor.isoWhiskerLeft L e,NatTrans.ext (funext fun M ↦ NatTrans.congr_app he (L.obj M))⟩

private theorem conjugate_naturality {B C D : Type*} [Category* B] [Category* C] [Category* D]
    {L L' : B ⥤ C} (e : L ≅ L') {F : C ⥤ D} (u : F ⟶ F) :
    conjugate (Functor.whiskerLeft L u) (Functor.whiskerLeft L' u) :=
  ⟨Functor.isoWhiskerRight e F,NatTrans.ext (funext fun M ↦ (u.naturality (e.hom.app M)).symm)⟩

omit [IsAlgClosed Ω] [AlgebraicGeometry.IsNoetherian X] [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] in
private theorem compactCoefficientConjugate (i : ℤ) :
    conjugate (Functor.whiskerRight (φ A i) (res)) (w (rSh X) (φ ℤ_[2] i)) :=
  ⟨compactCoefficientSheafIso (Ω:=Ω) ρ f J i,compactCoefficientSheafIso_frobenius (Ω:=Ω) ρ f J i p a card⟩

include ρ in
/-- Pointwise Leray in the coefficient algebra A. The same natural
isomorphism intertwines Frobenius and all morphisms of dyadic torsion sheaves. -/
theorem coefficientCompactRowPoint (i : ℕ) :
    ∃ e : (U) ⋙ (R A i) ⋙ (H₀ A) ≅ (U) ⋙ (H A i),
      w (U) (w (R A i) (φ₀ A)) ≫ e.hom = e.hom ≫ w (U) (φ A i) := by
  let T := (IsLPowerTorsion 2 X).lift ((U) ⋙ (rSh X)) (fun F ↦ by
    obtain ⟨m,ann⟩ := F.property
    refine ⟨m,?_⟩
    change 2^m • 𝟙 ((rSh X).obj F.obj) = 0
    rw [← (rSh X).map_id,← (rSh X).map_nsmul,ann,(rSh X).map_zero])
  obtain ⟨e,ce⟩ := dyadicCompactRowPoint (Ω:=Ω) f J p a card i
  let row := lowerShriekHomologyRestrictScalarsIso ρ f J i
  let F := (U) ⋙ (R A i) ⋙ (H₀ A)
  let G := (U) ⋙ (H A i)
  let u := w (U) (w (R A i) (φ₀ A))
  let v := w (U) (φ A i)
  have point := conjugate_precomp ((U) ⋙ (R A i))
    (compactCoefficientConjugate (Ω:=Ω) ρ (𝟙 (P)) (J₀) p a card 0)
  have changeRow := conjugate_naturality (Functor.isoWhiskerLeft (U) row.symm) (φ₀ ℤ_[2])
  have dyadic := conjugate_precomp T (show conjugate _ _ from ⟨e,ce⟩)
  have fibre := conjugate_precomp (U) (conjugate_symm (compactCoefficientConjugate (Ω:=Ω) ρ f J p a card i))
  have compared : conjugate (Functor.whiskerRight u (res)) (Functor.whiskerRight v (res)) :=
    conjugate_trans point (conjugate_trans changeRow (conjugate_trans dyadic fibre))
  obtain ⟨forgetIso,comm⟩ := compared
  have linearF (M : Q) (c : A) :
      F.map (ObjectProperty.homMk ((etaleModuleSMul X c).app M.obj)) = c • 𝟙 (F.obj M) := by
    have := compactSupportSheafCohomology_linear A (𝟙 (P)) (J₀) Ω 0
    change (H₀ A).map ((R A i).map ((etaleModuleSMul X c).app M.obj)) = _
    rw [lowerShriekHomology_map_etaleModuleSMul]
    simp only [etaleModuleSMul_app_eq_smul_id,Functor.map_smul]
    exact congrArg (c • ·) ((H₀ A).map_id _)
  have linearG (M : Q) (c : A) :
      G.map (ObjectProperty.homMk ((etaleModuleSMul X c).app M.obj)) = c • 𝟙 (G.obj M) := by
    have := compactSupportSheafCohomology_linear A f J Ω i
    change (H A i).map ((etaleModuleSMul X c).app M.obj) = _
    simp only [etaleModuleSMul_app_eq_smul_id,Functor.map_smul]
    exact congrArg (c • ·) ((H A i).map_id _)
  exact liftRowIso ρ F G u v forgetIso (fun M c ↦
    ⟨ObjectProperty.homMk ((etaleModuleSMul X c).app M.obj),linearF M c,linearG M c⟩) comm

end DimensionGrowth.Deligne
