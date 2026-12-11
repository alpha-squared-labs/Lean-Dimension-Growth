/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightOrderLimitFrobenius
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderCompactComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSheafCohomologyLinear
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPartStalkCompactSupport

/-! Compact cohomology of a split coefficient quotient carries the very
same geometric Frobenius after character specialization. The comparison
starts with the actual sheaves, so it applies simultaneously to all maps
of a tower and to sheafified extension of coefficients. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EtaleCompactSections EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {R S L : Type} [CommRing R] [CommRing S] [CommRing L] (π : R →+* S) (h : S →+* L)
    (s : (ModuleCat.restrictScalars.{0} π).obj (ModuleCat.of S S) →ₗ[R] R) (sec : ∀ c, π (s c) = c)
    {E Ω : Type} [Field E] [Fintype E] [Field Ω] [Algebra E Ω] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of E)) (J : CompactificationOf (Over.mk f)) (i : ℤ)
    (p q : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^q)
local notation "up" A:arg => sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} A)
local notation "H" A:arg => compactSupportSheafCohomology A f J Ω i
local notation "φ" A:arg => compactSupportSheafFrobenius A f J Ω p q card i
local notation "limExt" j:arg => (lim : (ℕᵒᵖ ⥤ _) ⥤ _) ⋙ ModuleCat.extendScalars.{0,0,1} j
local notation "ext" => ModuleCat.extendScalars.{0,0,0} π
local notation "bigRes" => ModuleCat.restrictScalars.{1} π
local notation "smallRes" => restrictCoeff X π
local notation "w" => Functor.whiskerLeft
variable (D : ℕᵒᵖ ⥤ ModSheaf X R)

private theorem map_commuting {B C : Type*} [Category* B] [Category* C] (F : B ⥤ C)
    {V W : B} {a : V ⟶ V} {b : W ⟶ W} {u : V ⟶ W} (eq : a ≫ u = u ≫ b) :
    F.map a ≫ F.map u = F.map u ≫ F.map b :=
  ((F.map_comp _ _).symm.trans (F.congr_map eq)).trans (F.map_comp _ _)

section Sectionwise
variable [X.smallEtaleTopology.HasSheafCompose (ModuleCat.extendScalars.{0,0,0} π)]
local notation "C" => sheafCompose X.smallEtaleTopology (ext)
local notation "A₀" => D ⋙ (C) ⋙ (smallRes)
local notation "H₀" => (up R) ⋙ (H R)
local notation "z₀" => w ((A₀) ⋙ (up R)) (φ R)
local notation "w₀" => w (D ⋙ (up R)) (φ R)

include s sec in
private theorem compactOrder_projector :
    ∃ e : (limExt (h.comp π)).obj ((A₀) ⋙ (H₀)) ≅ (limExt (h.comp π)).obj (D ⋙ (H₀)),
      (limExt (h.comp π)).map (z₀) ≫ e.hom = e.hom ≫ (limExt (h.comp π)).map (w₀) := by
  let r := splitCoefficientSheafRetract (V:=X) π s sec
  let t : Retract ((A₀) ⋙ (H₀)) (D ⋙ (H₀)) :=
    (r.map ((Functor.whiskeringLeft _ _ _).obj D)).map ((Functor.whiskeringRight _ _ _).obj (H₀))
  let b := s (1 : S)
  have one : (h.comp π) b = 1 := (congrArg h (sec (1 : S))).trans (map_one h)
  have proj (j : ℕᵒᵖ) : t.r.app j ≫ t.i.app j = b • 𝟙 ((D ⋙ (H₀)).obj j) := by
    change (H₀).map (r.r.app (D.obj j)) ≫ (H₀).map (r.i.app (D.obj j)) = _
    rw [← Functor.map_comp,splitCoefficientSheaf_projector]
    have lift : (up R).map (b • 𝟙 (D.obj j)) = b • 𝟙 ((up R).obj (D.obj j)) := by
      apply Sheaf.hom_ext
      ext U x
      rfl
    have := compactSupportSheafCohomology_linear R f J Ω i
    change (H R).map ((up R).map (b • 𝟙 (D.obj j))) = _
    rw [lift,Functor.map_smul]
    exact congrArg (b • ·) ((H R).map_id _)
  refine ⟨specializeTowerRetractIso (h.comp π) t b one proj,
    specializeTowerRetractIso_intertwines (h.comp π) t b one proj _ _ ?_⟩
  exact NatTrans.ext (funext fun j ↦ ((φ R).naturality ((up R).map (r.i.app (D.obj j)))).symm)

include s sec in
private theorem sectionwiseOrder_compactFrobenius :
    ∃ e : (limExt h).obj (((D ⋙ (C)) ⋙ (up S)) ⋙ (H S)) ≅ (limExt (h.comp π)).obj (D ⋙ (H₀)),
      (limExt h).map (w ((D ⋙ (C)) ⋙ (up S)) (φ S)) ≫ e.hom = e.hom ≫ (limExt (h.comp π)).map (w₀) := by
  let B := (D ⋙ (C)) ⋙ (up S)
  let Z := B ⋙ (H S)
  let z := w B (φ S)
  let e₁ := restrictOrderLimitIso π h (fun c ↦ ⟨s c,sec c⟩)
  let e₂ : Z ⋙ (bigRes) ≅ (A₀) ⋙ (H₀) :=
    Functor.isoWhiskerLeft B (compactCoefficientSheafIso (Ω:=Ω) π f J i)
  obtain ⟨e₃,c₃⟩ := compactOrder_projector (Ω:=Ω) π h s sec f J i p q card D
  refine ⟨(e₁.app Z).symm ≪≫ (limExt (h.comp π)).mapIso e₂ ≪≫ e₃,?_⟩
  have c₁ := e₁.inv.naturality z
  have c₂ : Functor.whiskerRight z (bigRes) ≫ e₂.hom = e₂.hom ≫ (z₀) := by
    apply NatTrans.ext
    funext j
    exact NatTrans.congr_app (compactCoefficientSheafIso_frobenius (Ω:=Ω) π f J i p q card) (B.obj j)
  exact comm_comp_of_comm c₁ (comm_comp_of_comm (map_commuting (limExt (h.comp π)) c₂) c₃)
end Sectionwise

include s sec in
/-- Extension on actual input sheaves to the split quotient, followed by compact
Frobenius and the inverse limit, realizes the original specialized operator. -/
theorem splitOrder_compactFrobenius :
    ∃ e : (limExt h).obj (((D ⋙ extendCoeff X π) ⋙ (up S)) ⋙ (H S)) ≅
        (limExt (h.comp π)).obj ((D ⋙ (up R)) ⋙ (H R)),
      (limExt h).map (w ((D ⋙ extendCoeff X π) ⋙ (up S)) (φ S)) ≫ e.hom =
      e.hom ≫ (limExt (h.comp π)).map (w (D ⋙ (up R)) (φ R)) := by
  have := splitCoefficient_hasSheafCompose (V:=X) π s sec
  let C := sheafCompose X.smallEtaleTopology (ext)
  let a : C ≅ extendCoeff X π :=
    Functor.isoWhiskerLeft C (sheafificationNatIso X.smallEtaleTopology (ModuleCat.{0} S))
  let z := Functor.isoWhiskerRight (Functor.isoWhiskerLeft D a.symm) (up S)
  let b := Functor.isoWhiskerRight z (H S)
  obtain ⟨e,ce⟩ := sectionwiseOrder_compactFrobenius (Ω:=Ω) π h s sec f J i p q card D
  refine ⟨(limExt h).mapIso b ≪≫ e,comm_comp_of_comm (map_commuting (limExt h) ?_) ce⟩
  exact NatTrans.ext (funext fun j ↦ ((φ S).naturality (z.hom.app j)).symm)

end DimensionGrowth.Deligne
