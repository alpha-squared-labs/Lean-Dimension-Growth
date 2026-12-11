/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.SpecialFibreProjection
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.OrdinaryTaylorExpansion
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuadraticSyzygy
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! Reduction of a plane conic at an ordinary surface residue. A primitive
factor still divides the specialization of the restricted surface. A singular
affine zero on a quadratic over the residue field gives a whole geometric
line through that zero, including when the quadratic has dropped degree. -/

public noncomputable section
open NumberField MvPolynomial
namespace DimensionGrowth

/-- Gauss divisibility at a prescribed prime of an arbitrary number field.
The quotient and the scalar that clears its denominators need not be integral
in the original presentation. -/
theorem primePrimitiveFactor_reduces {K k : Type} [Field K] [NumberField K] [Field k]
    {n : ℕ} (red : 𝓞 K →+* k) (sur : Function.Surjective red) (q H : Poly (𝓞 K) n)
    (primitive : map red q ≠ 0) (divides : map (algebraMap (𝓞 K) K) q ∣ map (algebraMap (𝓞 K) K) H) :
    map red q ∣ map red H := by
  by_cases z : map red H = 0
  · rw [z]; exact dvd_zero _
  let p := RingHom.ker red
  let : p.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  let φ := algebraMap (𝓞 K) K
  obtain ⟨F,fac⟩ := divides
  have nz : F ≠ 0 := by
    rintro rfl
    have h : H = 0 := (map_injective _ RingOfIntegers.coe_injective) (show map φ H = map φ 0 by simpa using fac)
    exact z (by simp [h])
  obtain ⟨L,a,na,eq,i,unit⟩ := primePrimitiveMvPolynomial F nz p (NeZero.ne p)
  have nonzero : map red L ≠ 0 := fun h ↦ unit (by rw [RingHom.mem_ker,← coeff_map,h]; rfl)
  let G := q*L
  have model : map φ G = C a * map φ H := by
    change map φ (q*L) = _
    rw [map_mul,eq,fac]; ring
  have redG : map red G ≠ 0 := by simpa only [G,map_mul] using mul_ne_zero primitive nonzero
  obtain ⟨u,nu⟩ := exists_coeff_ne_zero redG
  rw [coeff_map] at nu
  have scalar (d) : φ (G.coeff d) = a*φ (H.coeff d) := by
    simpa only [coeff_map,coeff_C_mul] using congrArg (fun g : Poly K n ↦ g.coeff d) model
  have proportional : C (red (G.coeff u))*map red H = C (red (H.coeff u))*map red G := by
    ext d
    have cross : G.coeff u*H.coeff d = H.coeff u*G.coeff d := RingOfIntegers.coe_injective (by
      change φ (_*_) = φ (_*_)
      rw [map_mul,map_mul,scalar,scalar]; ring)
    simp only [coeff_C_mul,coeff_map,← map_mul,cross]
  have factor : map red H = C (red (G.coeff u))⁻¹*(C (red (H.coeff u))*map red G) := by
    rw [← proportional,← mul_assoc,← map_mul,inv_mul_cancel₀ nu,map_one,one_mul]
  rw [factor]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by rw [show G = q*L from rfl,map_mul]; exact dvd_mul_right ..) _) _

/-- Over an algebraic closure, all points on some affine line through a
singular zero of a polynomial of degree at most two are again zeros. -/
theorem singularPlaneQuadric_line {k : Type} [Field k] [IsAlgClosed k] (q : Poly k 2) (r : Vec k 2)
    (degree : q.totalDegree ≤ 2) (on : eval r q = 0) (sing : ∀ j, eval r (pderiv j q) = 0) :
    ∃ v : Vec k 2, v ≠ 0 ∧ ∀ t : k, eval (t • v+r) q = 0 := by
  let g := affineTranslate r q
  have bound : g.totalDegree ≤ 2 := (affineTranslate_degree r q).le.trans degree
  have zero : g.coeff 0 = 0 := by
    simpa only [g,eval_zero,constantCoeff_eq,zero_add,on] using affineTranslate_eval r 0 q
  have linear : homogeneousComponent 1 g = 0 := by simp [g,translatedCubic_linearPart,sing,linForm]
  have sum : ∑ t ∈ Finset.range 3, homogeneousComponent t g = g := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ bound)),sum_homogeneousComponent]
    intro i _ outside; exact homogeneousComponent_eq_zero _ _ (by simpa using outside)
  have eq : homogeneousComponent 2 g = g := by
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,homogeneousComponent_zero,zero,map_zero,
      linear,zero_add,add_zero] using sum
  have hom : g.IsHomogeneous 2 := eq ▸ homogeneousComponent_mem 2 g
  have root : ∃ v : Vec k 2, v ≠ 0 ∧ eval v g = 0 := by
    by_contra! none
    have rel := binaryForms_relPrime g g (fun x hx _ ↦ by_contra fun nx ↦ none x nx hx)
    have unit := rel (dvd_refl g) (dvd_refl g)
    have h := (isUnit_iff_totalDegree_of_isReduced.mp unit).2
    rw [hom.totalDegree unit.ne_zero] at h; omega
  obtain ⟨v,nv,hv⟩ := root
  exact ⟨v,nv,fun t ↦ (affineTranslate_eval r (t • v) q).symm.trans (by rw [hom.eval_smul,hv,mul_zero])⟩

theorem ordinaryPlaneConic_smooth {k : Type} [Field k] (H q : Poly k 2) (r : Vec k 2)
    (divides : q ∣ H) (degree : q.totalDegree ≤ 2) (on : eval r q = 0)
    (ordinary : ∀ v : Vec (Alg k) 2, v ≠ 0 → ∃ t : Alg k, eval (t • v + algebraMap k (Alg k) ∘ r) (geometric H) ≠ 0) :
    ∃ j, eval r (pderiv j q) ≠ 0 := by
  let ι := algebraMap k (Alg k)
  by_contra! sing
  have bound : (geometric q).totalDegree ≤ 2 := (Finset.sup_mono (support_map_subset ι q)).trans degree
  obtain ⟨v,nv,line⟩ := singularPlaneQuadric_line (geometric q) (ι ∘ r) bound
    (by rw [geometric,← map_eval,on,map_zero]) (fun i ↦ by rw [geometric,pderiv_map,← map_eval,sing,map_zero])
  obtain ⟨t,off⟩ := ordinary v nv
  obtain ⟨L,eq⟩ := divides
  apply off
  rw [geometric,eq,map_mul,map_mul]
  exact mul_eq_zero_of_left (line t) _

end DimensionGrowth
