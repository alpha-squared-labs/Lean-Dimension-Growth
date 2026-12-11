/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChow
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Nullstellensatz

/-! A quadratic Chow equation specified by geometric incidence and the
plane-contraction equation have proportional values on all test lines.
The scalar is common to every line. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The six minors with the first vector fixed. -/
def pluckerSlice (v : Vec k 4) : Vec k 4 →ₗ[k] Vec k 6 where
  toFun := pluckerSix v
  map_add' a b := by
    funext i
    fin_cases i <;> simp [pluckerSix] <;> ring
  map_smul' c a := by
    funext i
    fin_cases i <;> simp [pluckerSix] <;> ring

@[simp] theorem pluckerSlice_apply (v w : Vec k 4) : pluckerSlice v w = pluckerSix v w := rfl

theorem pluckerSix_self (v : Vec k 4) : pluckerSix v v = 0 := by
  funext i
  fin_cases i <;> simp [pluckerSix,mul_comm]

theorem pluckerSix_swap (v w : Vec k 4) : pluckerSix w v = -pluckerSix v w := by
  funext i
  fin_cases i <;> simp [pluckerSix] <;> ring

theorem pluckerSix_smul_left (c : k) (v w : Vec k 4) :
    pluckerSix (c • v) w = c • pluckerSix v w := by
  rw [pluckerSix_swap w,show pluckerSix w (c • v) = c • pluckerSix w v from (pluckerSlice w).map_smul c v,
    pluckerSix_swap v w,smul_neg,neg_neg]

private theorem quadratic_zero {n : ℕ} {G : Poly k n} (hg : G.IsHomogeneous 2) : eval 0 G = 0 := by
  simpa using hg.eval_smul 0 (0 : Vec k n)

private theorem test_swap {Ψ : Poly k 6} (hom : Ψ.IsHomogeneous 2) (v w : Vec k 4) :
    eval (pluckerSix w v) Ψ = eval (pluckerSix v w) Ψ := by
  rw [pluckerSix_swap v w,← neg_one_smul k,hom.eval_smul]
  simp

/-- Incidence gives the same zero test on the entire space of vector pairs.
Dependent pairs give the zero Plücker vector on both sides. -/
theorem chowConic_contraction_zero_iff [CharZero k] (y : Vec k 4) (Q : Poly k 4)
    (hom : Q.IsHomogeneous 2) (Ψ : Poly k 6)
    (chow : chowConic (K := k) {z | dot (algebraMap k (Alg k) ∘ y) z = 0 ∧
      eval z (geometric Q) = 0} Ψ) (v w : Vec (Alg k) 4) :
    eval (pluckerSix v w) (geometric Ψ) = 0 ↔
      eval (dot (algebraMap k (Alg k) ∘ y) v • w - dot (algebraMap k (Alg k) ∘ y) w • v)
        (geometric Q) = 0 := by
  by_cases ind : LinearIndependent (Alg k) ![v,w]
  · exact (chow.2.2.2 v w ind).trans (planeQuadric_line_incidence _ _ (hom.map _) v w ind).symm
  have zero : pluckerSix v w = 0 := by
    by_cases hw : w = 0
    · exact hw ▸ (pluckerSlice v).map_zero
    have ex : ∃ a : Alg k, a • w = v := by
      by_contra! h
      exact ind (linearIndependent_fin2.mpr ⟨hw,h⟩)
    obtain ⟨a,rfl⟩ := ex
    rw [pluckerSix_smul_left,pluckerSix_self,smul_zero]
  rw [← pluckerContraction_value,zero,Matrix.mulVec_zero,geometric,geometric,quadratic_zero (chow.1.map _),
    quadratic_zero (hom.map _)]

/-- A polynomial with no zeros along an affine line over an algebraically
closed field takes the same value at both endpoints. -/
private theorem constant_on_line [IsAlgClosed k] {n : ℕ} (G : Poly k n) (u v : Vec k n)
    (nz : ∀ a : k, eval (u + a • (v-u)) G ≠ 0) : eval v G = eval u G := by
  let p := eval₂Hom Polynomial.C (fun i ↦ Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i-u i)) G
  have value (a : k) : p.eval a = eval (u + a • (v-u)) G := by
    change Polynomial.evalRingHom a (eval₂Hom _ _ G) = _
    have comp : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id k := by ext t; simp
    rw [map_eval₂Hom,comp]
    simp only [map_add,map_mul,Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_X]
    rfl
  have deg : p.degree = 0 := by
    by_contra h
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p h
    exact nz a ((value a).symm.trans ha)
  have fixed := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr deg.le)
  have h : p.eval 1 = p.eval 0 := by rw [fixed]; simp
  simpa only [value,one_smul,zero_smul,add_zero,add_sub_cancel] using h

/-- Over a geometric plane frame with irreducible restricted quadratic,
the incidence values agree up to one nonzero scalar. -/
theorem planeQuadric_tests_proportional [IsAlgClosed k] (y : Vec k 4) (ny : y ≠ 0)
    (Q : Poly k 4) (qhom : Q.IsHomogeneous 2) (Ψ : Poly k 6) (hom : Ψ.IsHomogeneous 2)
    (J : Vec k 3 →ₗ[k] Vec k 4) (frame : LinearMap.range J = LinearMap.ker (dotProductEquiv k _ y))
    (irr : Irreducible (linearPullback J Q))
    (zeros : ∀ v w : Vec k 4, eval (pluckerSix v w) Ψ = 0 ↔
      eval (dot y v • w - dot y w • v) Q = 0) :
    ∃ c : k, c ≠ 0 ∧ ∀ v w : Vec k 4, eval (pluckerSix v w) Ψ =
      c * eval (dot y v • w - dot y w • v) Q := by
  let m := dotProductEquiv k (Fin 4) y
  obtain ⟨e,he⟩ := (LinearMap.surjective_iff_ne_zero.mpr ((dotProductEquiv k _).map_ne_zero_iff.mpr ny)) 1
  have one : m e = 1 := he
  let T := linearPullback J Q
  let G := linearPullback ((pluckerSlice e).comp J) Ψ
  have mJ (x : Vec k 3) : m (J x) = 0 := frame.le ⟨x,rfl⟩
  have test (x : Vec k 3) : eval x G = 0 ↔ eval x T = 0 := by
    change eval x (linearPullback _ _) = 0 ↔ eval x (linearPullback _ _) = 0
    rw [eval_linearPullback,eval_linearPullback]
    have h := zeros e (J x)
    change _ ↔ eval (m e • J x - m (J x) • e) Q = 0 at h
    simpa only [LinearMap.comp_apply,pluckerSlice_apply,one,mJ,one_smul,zero_smul,sub_zero] using h
  let I : Ideal (Poly k 3) := Ideal.span {T}
  have prime : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have van : G ∈ vanishingIdeal k (zeroLocus k I) := fun x hx ↦ (test x).mpr (hx T (Ideal.subset_span rfl))
  rw [IsPrime.vanishingIdeal_zeroLocus] at van
  obtain ⟨D,hD⟩ := Ideal.mem_span_singleton.mp van
  have top := congrArg (homogeneousComponent 2) (hD.trans (mul_comm ..))
  have ghom : G.IsHomogeneous 2 := homogeneous_linearPullback _ hom
  have thom : T.IsHomogeneous 2 := homogeneous_linearPullback _ qhom
  simp only [homogeneousComponent_eq_self ghom,component_mul_form thom,le_refl,ite_true,
    Nat.sub_self,homogeneousComponent_zero] at top
  let c := D.coeff 0
  have atPlane (z : Vec k 4) (hz : m z = 0) : eval (pluckerSix e z) Ψ = c * eval z Q := by
    obtain ⟨x,rfl⟩ := (frame.ge hz : z ∈ LinearMap.range J)
    simpa only [G,T,c,eval_linearPullback,LinearMap.comp_apply,pluckerSlice_apply,map_mul,eval_C] using congrArg (eval x) top
  have nc : c ≠ 0 := by
    intro h
    apply irr.ne_zero
    exact MvPolynomial.funext fun x ↦ ((test x).mp (by rw [top,show D.coeff 0 = 0 from h,map_zero,zero_mul,map_zero])).trans
      (map_zero _).symm
  -- Keep the point of intersection with the plane fixed while varying the
  -- transverse vector inside the affine hyperplane m=1.
  have normalized (v z : Vec k 4) (hv : m v = 1) (hz : m z = 0) :
      eval (pluckerSix v z) Ψ = c * eval z Q := by
    have atOne (a : Vec k 4) (ha : m a = 1) : eval (pluckerSix a z) Ψ = 0 ↔ eval z Q = 0 := by
      have h := zeros a z
      change _ ↔ eval (m a • z - m z • a) Q = 0 at h
      simpa only [ha,hz,one_smul,zero_smul,sub_zero] using h
    by_cases zero : eval z Q = 0
    · rw [(atOne v hv).mpr zero,zero,mul_zero]
    have eq := constant_on_line (linearPullback (pluckerSlice z) Ψ) e v fun a ↦ by
      rw [eval_linearPullback]
      change eval (pluckerSix z _) Ψ ≠ 0
      rw [test_swap hom _ z]
      exact zero ∘ (atOne _ (by rw [map_add,map_smul,map_sub,hv,one,sub_self,smul_zero,add_zero])).mp
    simp only [eval_linearPullback,pluckerSlice_apply] at eq
    exact (test_swap hom z v).trans (eq.trans ((test_swap hom e z).trans (atPlane z hz)))
  have transverse (v w : Vec k 4) (hv : m v ≠ 0) :
      eval (pluckerSix v w) Ψ = c * eval (m v • w - m w • v) Q := by
    let z := m v • w - m w • v
    let u := (m v)⁻¹ • v
    have hu : m u = 1 := by simp [u,hv]
    have hz : m z = 0 := by simp [z,mul_comm]
    have testv : pluckerSix u z = pluckerSix v w := by
      change pluckerSlice u (m v • w - m w • v) = _
      rw [map_sub,map_smul,map_smul]
      change m v • pluckerSix ((m v)⁻¹ • v) w - m w • pluckerSix ((m v)⁻¹ • v) v = _
      rw [pluckerSix_smul_left,pluckerSix_smul_left,pluckerSix_self,smul_zero,smul_zero,
        sub_zero,smul_smul,mul_inv_cancel₀ hv,one_smul]
    exact testv ▸ normalized u z hu hz
  refine ⟨c,nc,fun v w ↦ ?_⟩
  change eval (pluckerSix v w) Ψ = c * eval (m v • w - m w • v) Q
  by_cases hv : m v ≠ 0
  · exact transverse v w hv
  by_cases hw : m w ≠ 0
  · have h := transverse w v hw
    rw [test_swap hom v w,← neg_sub (m v • w) (m w • v),← neg_one_smul k,qhom.eval_smul] at h
    simpa using h
  have zero : eval (m v • w - m w • v) Q = 0 := by
    simp only [not_ne_iff.mp hv,not_ne_iff.mp hw,zero_smul,sub_zero,quadratic_zero qhom]
  rw [(zeros v w).mpr zero,zero,mul_zero]

end DimensionGrowth
