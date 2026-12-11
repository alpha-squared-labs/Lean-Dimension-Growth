/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationGraphFamily
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFamilyPrincipal

/-! Scaling the phase coordinate fixes the inverted Kummer coordinate and
gives an automorphism of the marked chart over the parameter base. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.ScalarDilation
open BettiIncidenceBaseChange Deligne
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] (n : ℕ)
local notation "p₀" => (0:Fin 2).natAdd n
local notation "p₁" => (1:Fin 2).natAdd n
local notation "C₀" => markedChartRing R (p₁)
local notation "loc" => algebraMap (Poly R (n+2)) (C₀)
local notation "π" => markedChartStructure R (p₁)
local notation "o" => markedChartOpen R (p₁)
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom φ)
local notation "scale" s:arg => graphScaleMap n (RingHom.id R) s

theorem graphScaleMap_kummer (s : R) : (scale s) (X (p₁)) = X (p₁) := by
  have ne : (p₁) ≠ (p₀) := fun e ↦ by have := congrArg Fin.val e; simp at this
  simp [graphScaleMap,ne]

def markedGraphScaleMap (s : R) : (C₀) →+* (C₀) :=
  principalChartMap (scale s) (X (p₁)) (X (p₁)) (graphScaleMap_kummer n s)

theorem markedGraphScaleMap_apply (s : R) (P : Poly R (n+2)) :
    markedGraphScaleMap n s ((loc) P) = (loc) ((scale s) P) := principalChartMap_apply ..

theorem markedGraphScaleMap_comp_inverse (s t : R) (h : t*s=1) :
    (markedGraphScaleMap n s).comp (markedGraphScaleMap n t) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X (p₁) : Poly R (n+2)))
  apply RingHom.ext
  intro P
  change markedGraphScaleMap n s (markedGraphScaleMap n t ((loc) P)) = (loc) P
  rw [markedGraphScaleMap_apply,markedGraphScaleMap_apply]
  exact congrArg (loc) (DFunLike.congr_fun (graphScaleMap_comp_inverse n s t h) P)

def markedGraphScaleEquiv (s : Rˣ) : (C₀) ≃+* (C₀) :=
  RingEquiv.ofRingHom (markedGraphScaleMap n s) (markedGraphScaleMap n (↑s⁻¹ : R))
    (markedGraphScaleMap_comp_inverse n _ _ s.inv_val) (markedGraphScaleMap_comp_inverse n _ _ s.val_inv)

theorem markedGraphScaleMap_base (s : R) (r : R) :
    markedGraphScaleMap n s (algebraMap R (C₀) r) = algebraMap R (C₀) r := by
  change markedGraphScaleMap n s ((loc) (MvPolynomial.C r)) = (loc) (MvPolynomial.C r)
  simp [markedGraphScaleMap_apply,graphScaleMap]

theorem markedGraphScaleMap_structure (s : R) : (sp (markedGraphScaleMap n s)) ≫ (π) = (π) := by
  have eq : (sp (markedGraphScaleMap n s)) ≫ (o) = (o) ≫ (sp (scale s)) := (principalChartMap_isPullback (scale s) (X (p₁)) (X (p₁)) (graphScaleMap_kummer n s)).w
  change _ ≫ (o) ≫ Spec.algebraMap R (Poly R (n+2)) = _
  rw [← Category.assoc,eq,Category.assoc]
  congr 1
  rw [Spec.algebraMap,←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun c ↦ by simp [graphScaleMap]

theorem markedGraphScaleMap_square (s : Rˣ) :
    IsPullback (sp (markedGraphScaleMap n (s:R))) (π) (π) (𝟙 _) := by
  have : IsIso (CommRingCat.ofHom (markedGraphScaleMap n (s:R))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (markedGraphScaleEquiv n s).bijective
  have : IsIso (sp (markedGraphScaleMap n (s:R))) := inferInstance
  exact IsPullback.of_horiz_isIso ⟨(markedGraphScaleMap_structure n (s:R)).trans (Category.comp_id _).symm⟩

/-- The constant tree pulled through the marked automorphism is the
relative scaled tree, as an equality of all selectors. -/
theorem markedGraphScaleMap_cut {K : Type} [CommRing K] (α : K →+* R) (s : R)
    (T : OpenClosedCut (Spec (.of (Poly K (n+2))))) :
    ((T.pull (sp (MvPolynomial.map (σ:=Fin (n+2)) α))).pull (o)).pull (sp (markedGraphScaleMap n s)) =
      (T.pull (sp (graphScaleMap n α s))).pull (o) := by
  have square : (sp (markedGraphScaleMap n s)) ≫ (o) = (o) ≫ (sp (scale s)) := (principalChartMap_isPullback (scale s) (X (p₁)) (X (p₁)) (graphScaleMap_kummer n s)).w
  have eq : (scale s).comp (MvPolynomial.map α) = graphScaleMap n α s := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [graphScaleMap]
    · intro i
      simp [graphScaleMap]
  simp only [OpenClosedCut.pull_comp]
  apply congrArg T.pull
  rw [← Category.assoc,square,Category.assoc,←Spec.map_comp]
  exact congrArg ((o) ≫ ·) (congrArg Spec.map (CommRingCat.hom_ext eq))

end DimensionGrowth.ScalarDilation
