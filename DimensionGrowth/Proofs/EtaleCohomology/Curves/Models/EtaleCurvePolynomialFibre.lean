/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveFibreDegree

/-! The local polynomial lifts used by the normalization of the affine
line detect exactly the positive orders of the translated coordinate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
namespace DimensionGrowth.EtaleCompactSections

variable {k : Type} [Field k] {C : Scheme.{0}} [IsIntegral C] (f : C ⟶ Spec (.of k))

/-- Pulling a scalar back to the generic stalk computes the map of fields
of the generic point over the base. -/
theorem functionFieldConstants_eq_genericPreimage :
    EtaleField.functionFieldConstants f = (Spec.preimage (C.fromSpecStalk (genericPoint C) ≫ f)).hom := by
  let g := Spec.preimage (C.fromSpecStalk (genericPoint C) ≫ f)
  have hg : Spec.map g = C.fromSpecStalk (genericPoint C) ≫ f := Spec.map_preimage _
  have h := Scheme.ΓSpecIso_inv_naturality g
  rw [hg,Scheme.Hom.comp_appTop,Scheme.fromSpecStalk_appTop] at h
  apply_fun (fun v ↦ v ≫ (Scheme.ΓSpecIso C.functionField).hom) at h
  simpa [EtaleField.functionFieldConstants,Category.assoc] using (congrArg CommRingCat.Hom.hom h.symm)

/-- The local integer order of a nonzero regular function agrees with the
length used to count multiplicities in a finite fibre. -/
theorem cartierLocalOrder_of_regular {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (a : Additive Kˣ) (r : R) (eq : a.toMul.val = algebraMap R K r) :
    (cartierLocalOrder R K a).toNat = (Ring.ord R r).toNat := by
  have nz : r ≠ 0 := fun h ↦ a.toMul.ne_zero (eq.trans (h ▸ map_zero _))
  have reg : r ∈ nonZeroDivisors R := by simpa using nz
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top reg)
  change (WithZero.log (Ring.ordFrac R a.toMul.val)).toNat = _
  rw [eq,Ring.ordFrac_eq_ord R,Ring.ordMonoidWithZeroHom_eq_coe R reg hn.symm,← hn]
  change (WithZero.log (WithZero.exp (n : ℤ))).toNat = (n : ℕ∞).toNat
  simp

/-- Constants of the structure morphism in an ordinary local ring. -/
def curveStalkConstants (x : C) : k →+* C.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ C.presheaf.germ ⊤ x trivial).hom

theorem curveStalkConstants_functionField (x : C) (b : k) :
    algebraMap (C.presheaf.stalk x) C.functionField (curveStalkConstants f x b) =
      EtaleField.functionFieldConstants f b := by
  have : Nonempty (⊤ : C.Opens) := ⟨⟨x,trivial⟩⟩
  exact C.algebraMap_germ_eq_germToFunctionField (show x ∈ (⊤ : C.Opens) from trivial) _

/-- A polynomial lift on the stalk with X-c a nonunit is equivalent to
positive order of t-c, for the specified polynomial coordinate map. -/
theorem curvePolynomialFibre_iff [IsLocallyNoetherian C] (x : C)
    [IsDiscreteValuationRing (C.presheaf.stalk x)] (t : C.functionField) (c : k)
    (nc : t ≠ EtaleField.functionFieldConstants f c) (φ : Polynomial k →+* C.functionField)
    (base : ∀ b : k, φ (Polynomial.C b) = EtaleField.functionFieldConstants f b) (param : φ X = t) :
    (∃ h : Polynomial k →+* C.presheaf.stalk x,
      (∀ b, algebraMap (C.presheaf.stalk x) C.functionField (h b) = φ b) ∧ ¬ IsUnit (h (X - Polynomial.C c))) ↔
      0 < C.ord (t - EtaleField.functionFieldConstants f c) x := by
  let R := C.presheaf.stalk x
  let i := algebraMap R C.functionField
  let u := curveStalkConstants f x
  have compat (b : k) : i (u b) = φ (Polynomial.C b) := (curveStalkConstants_functionField f x b).trans (base b).symm
  rw [← curveStalkConstants_functionField f x c]
  rw [curveFibrePoint_iff x t (u c) (fun e ↦ nc (e.trans (curveStalkConstants_functionField f x c)))]
  constructor
  · rintro ⟨h,over,bad⟩
    refine ⟨h X,(over X).trans param,?_⟩
    have hc : h (Polynomial.C c) = u c := (IsFractionRing.injective R C.functionField)
      ((over _).trans (compat c).symm)
    rw [map_sub,hc] at bad
    exact bad
  · rintro ⟨v,hv,bad⟩
    let h := Polynomial.eval₂RingHom u v
    have co : i.comp h = φ := by
      apply Polynomial.ringHom_ext
      · intro b
        simpa [h] using compat b
      · simpa [h,param] using hv
    refine ⟨h,RingHom.congr_fun co,?_⟩
    simpa [h] using bad

end DimensionGrowth.EtaleCompactSections
