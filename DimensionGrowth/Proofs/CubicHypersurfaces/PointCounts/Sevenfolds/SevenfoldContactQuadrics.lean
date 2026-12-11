/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSingularSecants
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A linear Gauss fibre through a smooth point carries one scalar
quadric. Its line discriminants give either two singular points on a
secant or a hyperplane of singular vectors in the Hessian kernel. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private theorem singularVector_smul {F : Poly k n} (hom : F.IsHomogeneous 3)
    {v : Vec k n} (hv : v ∈ singularCone F) (a : k) : a • v ∈ singularCone F := by
  refine ⟨by rw [hom.eval_smul,hv.1,mul_zero],fun i ↦ ?_⟩
  rw [(show (pderiv i F).IsHomogeneous 2 from hom.pderiv).eval_smul,hv.2 i,mul_zero]

private theorem distinctQuadraticRoots [IsAlgClosed k] [CharZero k] {a b c : k} (na : a ≠ 0)
    (nd : discrim a b c ≠ 0) : ∃ s t : k, s ≠ t ∧ a*(s*s)+b*s+c = 0 ∧ a*(t*t)+b*t+c = 0 := by
  obtain ⟨e,he⟩ := IsAlgClosed.exists_pow_nat_eq (discrim a b c) (by decide : 0 < 2)
  have ne : e ≠ 0 := fun zero ↦ nd (he.symm.trans (by simp [zero]))
  have roots := quadratic_eq_zero_iff na (by simpa only [sq] using he.symm)
  refine ⟨_,_,?_,(roots _).mpr (Or.inl rfl),(roots _).mpr (Or.inr rfl)⟩
  intro eq
  have neg := (div_left_inj₀ (mul_ne_zero (by norm_num : (2:k) ≠ 0) na)).mp eq
  exact ne (by linear_combination neg / 2)

private theorem twoSingularVectors_secant {F : Poly k n} (hom : F.IsHomogeneous 3) (x v : Vec k n)
    (s t : k) (ne : s ≠ t) (hs : v+s • x ∈ singularCone F) (ht : v+t • x ∈ singularCone F) :
    Fin.append x v ∈ singularSecantPairs F := by
  let a := (s-t)⁻¹
  refine ⟨_,singularVector_smul hom hs a,_,singularVector_smul hom ht (-a),-t,-s,?_⟩
  have first : a • (v+s • x)+(-a) • (v+t • x) = x := by
    funext i
    simp only [a,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp [sub_ne_zero.mpr ne]; ring
  have second : -t • (a • (v+s • x))+(-s) • ((-a) • (v+t • x)) = v := by
    funext i
    simp only [a,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp [sub_ne_zero.mpr ne]; ring
  rw [first,second]

/-- Closure of a projective linear Gauss fibre, stated only as
containment in the cubic and proportionality of the original gradients. -/
def linearGaussContact (F : Poly k n) (x : Vec k n) (L : Submodule k (Vec k n)) : Prop :=
  x ∈ L ∧ (∀ v ∈ L, eval v F = 0) ∧ ∀ v ∈ L, gradientAt F v ∈ k ∙ gradientAt F x

/-- A point passing both incidence tests cannot lie on a projective
linear Gauss fibre of dimension at least three. -/
theorem sevenfold_linearContact_small [IsAlgClosed k] [CharZero k] {F : Poly k 9}
    (hom : F.IsHomogeneous 3) (x : Vec k 9) (smooth : gradientAt F x ≠ 0)
    (kerDim : dimAtMost {p ∈ singularCone F | (hessian F x) *ᵥ p = 0} 2)
    (secDim : dimAtMost {v : Vec k 9 | Fin.append x v ∈ singularSecantPairs F} 2)
    (L : Submodule k (Vec k 9)) (contact : linearGaussContact F x L) : finrank k L ≤ 3 := by
  classical
  by_contra! rank
  obtain ⟨inL,van,direction⟩ := contact
  obtain ⟨j,nj⟩ := Function.ne_iff.mp smooth
  let Q := pderiv j F
  have qhom : Q.IsHomogeneous 2 := hom.pderiv
  have qx : eval x Q ≠ 0 := nj
  let l : Module.Dual k (Vec k 9) := (LinearMap.proj j).comp (hessian F x).mulVecLin
  let D := functionalPolynomial l ^ 2 - C (4*eval x Q) * Q
  have discr (v : Vec k 9) : eval v D = discrim (eval x Q) (l v) (eval v Q) := by
    simp [D,discrim,eval_functionalPolynomial]
  have lineZero (u : Vec k 9) (along : u ∈ k ∙ gradientAt F x) (coord : u j = 0) : u = 0 := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp along
    change a * gradientAt F x j = 0 at coord
    rw [(mul_eq_zero.mp coord).resolve_right nj,zero_smul]
  have singular (v) (hv : v ∈ L) (zero : eval v Q = 0) : v ∈ singularCone F :=
    ⟨van v hv,fun i ↦ congrFun (lineZero _ (direction v hv) zero) i⟩
  have value (v : Vec k 9) (t : k) :
      eval (v+t • x) Q = eval v Q + t*l v + t^2 * eval x Q := by
    have add := congrFun (cubicGradient_add hom v (t • x)) j
    rw [mulVec_smul,cubicHessian_mul_swap hom v x] at add
    change eval (v+t • x) Q = eval v Q + t*l v + eval (t • x) Q at add
    rwa [qhom.eval_smul] at add
  by_cases square : ∀ v ∈ L, eval v D = 0
  · let f := l.comp L.subtype
    let V := (LinearMap.ker f).map L.subtype
    have sub : (V : Set (Vec k 9)) ⊆ {p ∈ singularCone F | (hessian F x) *ᵥ p = 0} := by
      rintro _ ⟨p,hp,rfl⟩
      have lp : l p.val = 0 := hp
      have quadZero := (discr p.val).symm.trans (square p.val p.property)
      have product : (4*eval x Q)*eval p.val Q = 0 := by
        simpa only [discrim,lp,sq,zero_mul,zero_sub,neg_eq_zero] using quadZero
      have q0 := (mul_eq_zero.mp product).resolve_left (mul_ne_zero (by norm_num : (4:k) ≠ 0) qx)
      refine ⟨singular _ p.property q0,lineZero _ ?_ lp⟩
      have eq : (hessian F x) *ᵥ p.val = gradientAt F (x+p.val)-gradientAt F x-gradientAt F p.val := by
        rw [cubicGradient_add hom]; abel
      exact eq ▸ Submodule.sub_mem _ (Submodule.sub_mem _ (direction _ (L.add_mem inL p.property))
        (Submodule.mem_span_singleton_self _)) (direction _ p.property)
    have bound := affineDim_le_of_dimAtMost (dimAtMost_subset sub kerDim)
    rw [subspace_affineDim] at bound
    have fv : finrank k (LinearMap.ker f) ≤ 2 := by
      have h : finrank k V ≤ 2 := by exact_mod_cast bound
      rwa [show V = _ from rfl,Submodule.finrank_map_subtype_eq] at h
    have range := Submodule.finrank_le (LinearMap.range f)
    rw [finrank_self] at range
    have := f.finrank_range_add_finrank_ker
    omega
  · push Not at square
    obtain ⟨v,hv,nonzero⟩ := square
    let I := vanishingIdeal k (L : Set (Vec k 9))
    have rk : finrank k L = (finrank k L-1)+1 := by omega
    have prime : I.IsPrime := (subspaceIdeal_dimension L rk).1.2.1
    let S := {w : Vec k 9 | Fin.append x w ∈ singularSecantPairs F}
    have openDense : vanishingIdeal k S ≤ I := vanishingIdeal_le_prime_of_open I prime D
      (fun h ↦ nonzero (h _ hv)) S (by
        intro w hw nd
        have wL := (subspace_zeroLocus L).le hw
        obtain ⟨s,t,ne,first,second⟩ := distinctQuadraticRoots qx ((discr w) ▸ nd)
        have root (a : k) (eq : eval x Q*(a*a)+l w*a+eval w Q = 0) : w+a • x ∈ singularCone F := by
          apply singular _ (L.add_mem wL (L.smul_mem _ inL))
          rw [value]; linear_combination eq
        exact twoSingularVectors_secant hom x w s t ne (root s first) (root t second))
    have dim := (ringKrullDim_le_of_surjective (Ideal.Quotient.factor openDense)
      (Ideal.Quotient.factor_surjective openDense)).trans (affineDim_le_of_dimAtMost secDim)
    rw [show ringKrullDim (Poly k 9 ⧸ I) = finrank k L from subspace_affineDim L] at dim
    have : finrank k L ≤ 2 := by exact_mod_cast dim
    omega

/-- Only the general linearity and dimension of the Gauss fibre is
still needed in the small singular locus implication. -/
theorem sevenfold_smallSingular_of_contact [IsAlgClosed k] [CharZero k] {F : Poly k 9}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (rank : 8 ≤ effective F)
    (small : affineDim (singularCone F) ≤ 4)
    (generalContact : ¬6 ≤ affineDim (gaussCone F) → ∀ Z : Set (Vec k 9), dimAtMost Z 7 →
      ∃ x ∉ Z, eval x F = 0 ∧ gradientAt F x ≠ 0 ∧
        ∃ L : Submodule k (Vec k 9), 4 ≤ finrank k L ∧ linearGaussContact F x L) :
    6 ≤ affineDim (gaussCone F) := by
  by_contra low
  obtain ⟨Z,dim,tests⟩ := sevenfold_generalContactTests hom irr rank small
  obtain ⟨x,out,onF,regular,L,large,contact⟩ := generalContact low Z dim
  obtain ⟨kerDim,secDim⟩ := tests x out onF
  have := sevenfold_linearContact_small hom x regular kerDim secDim L contact
  omega

end DimensionGrowth
