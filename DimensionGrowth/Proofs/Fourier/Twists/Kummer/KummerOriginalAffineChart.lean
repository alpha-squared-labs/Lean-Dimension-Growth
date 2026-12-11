/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerSignAdicSummand
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerFrequencyCover

/-! On the actual fibre of a bounded twist, invert its given polynomial unit.
Every point of the mask lifts to this chart. The geometric sheets, deck action,
and additive phase are those of the original quadratic cover. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Twists
open KummerSign
set_option quotPrecheck false
variable {k : Type} [Field k] {p n m b : ℕ} (T : Twists k p n m) (z : Vec (Alg k) p)

def kummerUnitPolynomial : Poly (Alg k) n :=
  aeval (Fin.append (MvPolynomial.C ∘ z) (X : Fin n → Poly (Alg k) n)) (geometric T.unit)

theorem kummerUnitPolynomial_eval (x : Vec (Alg k) n) :
    eval x (T.kummerUnitPolynomial z) = eval (Fin.append z x) (geometric T.unit) := by
  unfold kummerUnitPolynomial
  change aeval (R := Alg k) x (aeval _ _) = _
  rw [comp_aeval_apply,aeval_eq_eval]
  congr 2
  funext i
  cases i using Fin.addCases <;> simp

theorem kummerUnitPolynomial_nonzero (size : T.size b) (x : Vec (Alg k) n) (hx : x ∈ T.domain z) :
    eval x (T.kummerUnitPolynomial z) ≠ 0 := by
  rw [T.kummerUnitPolynomial_eval]
  let par := Fin.append z (0 : Vec (Alg k) m)
  have nz := size.2.2.2.1.2.2.2.2.2 (Fin.append par x)
  have h : front (n := m) par = z := funext (Fin.append_left z 0)
  simp only [joint,Twists.family,Set.mem_ofPred_eq,Fin.append_left,Fin.append_right] at nz
  change x ∈ T.domain (front par) → eval (Fin.append (front par) x) (geometric T.unit) ≠ 0 at nz
  rw [h] at nz
  exact nz hx

abbrev kummerUnitChart := Localization.Away (T.kummerUnitPolynomial z)
abbrev chartUnit := algebraMap _ (T.kummerUnitChart z) (T.kummerUnitPolynomial z)
abbrev chartPhase (w : Vec (Alg k) m) := algebraMap _ (T.kummerUnitChart z) (T.phasePolynomial z w)

def kummerChartPoint (size : T.size b) (x : Vec (Alg k) n) (hx : x ∈ T.domain z) :
    T.kummerUnitChart z →+* Alg k :=
  IsLocalization.Away.lift (T.kummerUnitPolynomial z) (isUnit_iff_ne_zero.mpr (T.kummerUnitPolynomial_nonzero z size x hx))

theorem kummerChartPoint_unit (size : T.size b) (x : Vec (Alg k) n) (hx : x ∈ T.domain z) :
    T.kummerChartPoint z size x hx (T.chartUnit z) = eval (Fin.append z x) (geometric T.unit) :=
  (IsLocalization.Away.lift_eq ..).trans (T.kummerUnitPolynomial_eval z x)

theorem kummerChartPoint_phase (size : T.size b) (x : Vec (Alg k) n) (hx : x ∈ T.domain z)
    (w : Vec (Alg k) m) :
    T.kummerChartPoint z size x hx (T.chartPhase z w) = T.family.value (Fin.append z w) x := by
  rw [kummerChartPoint,chartPhase,IsLocalization.Away.lift_eq,T.phasePolynomial_eval]
  have h : front (Fin.append z w) = z := funext (Fin.append_left z w)
  have t : back (Fin.append z w) = w := funext (Fin.append_right z w)
  simp only [Twists.family,h,t]

theorem kummerChart_finiteEtale (size : T.size b) (pt : (T.domain z).Nonempty) (odd : ringChar k ≠ 2) :
    Algebra.Etale (T.kummerUnitChart z) (Cover (T.chartUnit z)) ∧
      Nonempty (Module.Basis (Fin 2) (T.kummerUnitChart z) (Cover (T.chartUnit z))) := by
  let := (T.kummerChartPoint z size pt.choose pt.choose_spec).domain_nontrivial
  have h : IsUnit (2 : Alg k) := isUnit_iff_ne_zero.mpr (by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd))
  exact cover_finiteEtale _ (IsLocalization.Away.algebraMap_isUnit (T.kummerUnitPolynomial z))
    (by simpa only [map_ofNat] using h.map (algebraMap (Alg k) (T.kummerUnitChart z)))

/-- A geometric étale lift over a point of the original mask is exactly a
last coordinate on its quadratic cover, with the original base and frequency. -/
def kummerChartSheets (size : T.size b) (x : Vec (Alg k) n) (hx : x ∈ T.domain z)
    (et : Algebra.Etale (T.kummerUnitChart z) (Cover (T.chartUnit z))) :
    (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (T.kummerChartPoint z size x hx)))).fiber.obj
        (siteObject (T.chartUnit z) et) ≃
      {v : Alg k // Fin.snoc (α := fun _ : Fin (n+1) ↦ Alg k) x v ∈ T.kummerCover.domain z} :=
  (liftRoot _ et _).trans (Equiv.subtypeEquivRight fun v ↦ by
    change v^2 = _ ↔ Fin.init (Fin.snoc (α := fun _ : Fin (n+1) ↦ Alg k) x v) ∈ T.domain z ∧
      (Fin.snoc (α := fun _ : Fin (n+1) ↦ Alg k) x v) (Fin.last n)^2 = eval (Fin.append z (Fin.init (Fin.snoc (α := fun _ : Fin (n+1) ↦ Alg k) x v))) (geometric T.unit)
    rw [Fin.init_snoc, Fin.snoc_last, T.kummerChartPoint_unit]
    simp [hx])

end DimensionGrowth.Twists
