/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptCartesian
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationConstantGraph

/-! The graph of a fraction N/D with Kummer unit D in the marked
affine space over an arbitrary parameter ring. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.RatioLeray
open BettiIncidenceBaseChange
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 160000
variable {A : Type} [CommRing A] {n : ℕ} (D N : Poly A n)
local notation "B" => Localization.Away D
local notation "inc" => algebraMap (Poly A n) (B)
local notation "w" => (1 : Fin 2).natAdd n
local notation "z" => (0 : Fin 2).natAdd n
local notation "j" => rename (Fin.castAdd 2 : Fin n → Fin (n+2)) (R:=A)
local notation "H" => markedChartRing A (w)
local notation "incH" => algebraMap (Poly A (n+2)) (H)
local notation "sp" a:arg => Spec.map (CommRingCat.ofHom (a))

def principalGraphEval : Poly A (n+2) →ₐ[A] (B) :=
  aeval (Fin.append (fun i : Fin n ↦ (inc) (X i)) ![chartFraction D N,(inc) D])
local notation "ev" => principalGraphEval D N

theorem principalGraphEval_spatial (F : Poly A n) : (ev) ((j) F) = (inc) F := by
  have eq : (ev).comp (j) = IsScalarTower.toAlgHom A (Poly A n) (B) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,rename_X,principalGraphEval,aeval_X,Fin.append_left]
    rfl
  exact DFunLike.congr_fun eq F

theorem principalGraphEval_value : (ev) (X (z)) = chartFraction D N := by simp [principalGraphEval]

theorem principalGraphEval_unit : (ev) (X (w)) = (inc) D := by simp [principalGraphEval]

/-- The original localized spatial source maps to the chart where the
weight coordinate is invertible. -/
def principalMarkedGraphMap : (H) →ₐ[A] (B) := IsLocalization.Away.liftAlgHom (X (w)) (f:=(ev))
  ((principalGraphEval_unit D N).symm ▸ IsLocalization.Away.algebraMap_isUnit (S:=B) D)
local notation "c" => principalMarkedGraphMap D N

theorem principalMarkedGraphMap_apply (F : Poly A (n+2)) : (c) ((incH) F) = (ev) F :=
  IsLocalization.Away.lift_eq (X (w)) ((principalGraphEval_unit D N).symm ▸ IsLocalization.Away.algebraMap_isUnit (S:=B) D) F

theorem principalMarkedGraphMap_surjective : Function.Surjective (c) := by
  intro y
  obtain ⟨m,F,hm⟩ := IsLocalization.Away.surj D y
  let x := X (w) (R:=A)
  refine ⟨(incH) ((j) F) * (IsLocalization.Away.invSelf (S:=H) x)^m,?_⟩
  apply ((IsLocalization.Away.algebraMap_isUnit (S:=B) D).pow m).mul_right_cancel
  rw [hm,map_mul,map_pow,principalMarkedGraphMap_apply,principalGraphEval_spatial,mul_assoc,←mul_pow]
  have eq : (c) (IsLocalization.Away.invSelf (S:=H) x) * (inc) D = 1 := by
    rw [←principalGraphEval_unit D N,←principalMarkedGraphMap_apply,←map_mul,mul_comm,
      IsLocalization.Away.mul_invSelf,map_one]
  rw [eq,one_pow,mul_one]

instance principalMarkedGraph_closed : IsClosedImmersion (sp (c).toRingHom) :=
  IsClosedImmersion.spec_of_surjective _ (principalMarkedGraphMap_surjective D N)

/-- The image in the unmarked affine space is given at every prime by
D being a unit in the residue field and the two graph equations. -/
theorem principalGraphEval_range (p : PrimeSpectrum (Poly A (n+2))) :
    p ∈ Set.range (PrimeSpectrum.comap (ev).toRingHom) ↔
      (j) D ∉ p.asIdeal ∧ X (w) - (j) D ∈ p.asIdeal ∧ (j) D * X (z) - (j) N ∈ p.asIdeal := by
  constructor
  · rintro ⟨q,rfl⟩
    change (ev) ((j) D) ∉ q.asIdeal ∧ (ev) (X (w) - (j) D) ∈ q.asIdeal ∧
      (ev) ((j) D * X (z) - (j) N) ∈ q.asIdeal
    rw [map_sub,map_sub,map_mul,principalGraphEval_value,principalGraphEval_unit,principalGraphEval_spatial,
      principalGraphEval_spatial,chartFraction_equation,sub_self,sub_self]
    exact ⟨fun h ↦ q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit D)),
      q.asIdeal.zero_mem,q.asIdeal.zero_mem⟩
  · rintro ⟨hd,hw,hz⟩
    let k := p.asIdeal.ResidueField
    let a := algebraMap (Poly A (n+2)) k
    have zero (F : Poly A (n+2)) : a F = 0 ↔ F ∈ p.asIdeal := Ideal.algebraMap_residueField_eq_zero
    let g := a.comp (j).toRingHom
    have unit : IsUnit (g D) := isUnit_iff_ne_zero.mpr (fun eq ↦ hd ((zero _).mp eq))
    let b := IsLocalization.Away.lift D (S:=B) unit
    have val (F : Poly A n) : b ((inc) F) = a ((j) F) := IsLocalization.Away.lift_eq D unit F
    have e : b.comp (ev).toRingHom = a := by
      apply MvPolynomial.ringHom_ext
      · intro u
        change b ((ev) (C u)) = a (C u)
        rw [←rename_C (Fin.castAdd 2 : Fin n → Fin (n+2)) u,principalGraphEval_spatial,val]
      · intro i
        cases i using Fin.addCases with
        | left i =>
          change b ((ev) (X (i.castAdd 2))) = a (X (i.castAdd 2))
          rw [←rename_X (Fin.castAdd 2 : Fin n → Fin (n+2)) i,principalGraphEval_spatial,val]
        | right i =>
          fin_cases i
          · change b ((ev) (X (z))) = a (X (z))
            rw [principalGraphEval_value]
            apply unit.mul_left_cancel
            change a ((j) D) * b (chartFraction D N) = a ((j) D) * a (X (z))
            have h := (zero _).mpr hz
            rw [map_sub,map_mul,sub_eq_zero] at h
            rw [h,←val D,←map_mul,chartFraction_equation,val]
          · change b ((ev) (X (w))) = a (X (w))
            rw [principalGraphEval_unit,val]
            have h := (zero _).mpr hw
            rw [map_sub,sub_eq_zero] at h
            exact h.symm
    let q : PrimeSpectrum (B) := ⟨RingHom.ker b,inferInstance⟩
    refine ⟨q,PrimeSpectrum.ext ?_⟩
    change RingHom.ker (b.comp (ev).toRingHom) = p.asIdeal
    rw [e,Ideal.ker_algebraMap_residueField]

end DimensionGrowth.RatioLeray
