/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.AffineCubicClosure
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext

/-! Projection from an affine double point in the singular-plane branch of
the ruled affine cubic estimate. In the original affine coordinates the two numerators are
vᵢG − XᵢQ and the denominator is the binary cubic at infinity. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def affineTranslate {R : Type*} [CommRing R] (v : Vec R n) (f : Poly R n) : Poly R n :=
  aeval (fun i ↦ X i + C (v i)) f

theorem affineTranslate_eval {R : Type*} [CommRing R] (v x : Vec R n) (f : Poly R n) :
    eval x (affineTranslate v f) = eval (x+v) f := by
  change aeval (R := R) x (aeval _ f) = _
  rw [comp_aeval_apply]
  simp only [map_add,aeval_X,aeval_C,Algebra.algebraMap_self_apply]
  rfl

theorem affineTranslate_degree (v : Vec k n) (f : Poly k n) :
    (affineTranslate v f).totalDegree = f.totalDegree := by
  have upper (u : Vec k n) (g : Poly k n) : (affineTranslate u g).totalDegree ≤ g.totalDegree :=
    (totalDegree_aeval_le (D := 1) g (fun i _ ↦ (totalDegree_add ..).trans
      (max_le (TauCeti.totalDegree_X_le _) (by simp)))).trans_eq (mul_one _)
  let T (u : Vec k n) := aeval (R := k) (fun i ↦ X i+C (u i))
  have inv : (T (-v)).comp (T v) = AlgHom.id k (Poly k n) := by ext i; simp [T]
  have back : affineTranslate (-v) (affineTranslate v f) = f := DFunLike.congr_fun inv f
  exact le_antisymm (upper v f) ((congrArg totalDegree back).ge.trans (upper (-v) (affineTranslate v f)))

theorem affineTranslate_irreducible {f : Poly k n} (irr : Irreducible f) (v : Vec k n) :
    Irreducible (affineTranslate v f) := by
  let a (u : Vec k n) := aeval (R := k) (fun i ↦ X i + C (u i))
  let e : Poly k n ≃ₐ[k] Poly k n := AlgEquiv.ofAlgHom (a v) (a (-v))
    (by ext i; simp [a]) (by ext i; simp [a])
  exact (MulEquiv.irreducible_iff e).mpr irr

theorem affineTranslate_map {R L : Type*} [CommRing R] [CommRing L] (ι : R →+* L) (v : Vec R n) (f : Poly R n) :
    MvPolynomial.map ι (affineTranslate v f) = affineTranslate (ι ∘ v) (MvPolynomial.map ι f) := by
  have var (i : Fin n) : MvPolynomial.map ι (X i + C (v i)) = X i + C (ι (v i)) := by simp
  have h := map_aeval_eq_aeval_map ι (MvPolynomial.map (σ := Fin n) ι) (by ext; simp) f (fun i ↦ X i + C (v i))
  simpa only [affineTranslate,var,Function.comp_apply] using h

theorem affineTranslate_pderiv (i : Fin n) (v : Vec k n) (f : Poly k n) :
    pderiv i (affineTranslate v f) = affineTranslate v (pderiv i f) := by
  rw [affineTranslate,pderiv_aeval]
  simp [affineTranslate,pderiv_X,Pi.single_apply]

/-- Homogeneous equations of the same degree are determined by their
polynomial values on the chart with last coordinate one. -/
theorem homogeneous_ext_affineChart [Infinite k] {d : ℕ} {F H : Poly k (n+1)}
    (hf : F.IsHomogeneous d) (hh : H.IsHomogeneous d)
    (agree : ∀ x : Vec k n, eval (Fin.snoc x 1) F = eval (Fin.snoc x 1) H) : F = H := by
  apply mul_right_cancel₀ (MvPolynomial.X_ne_zero (Fin.last n))
  apply MvPolynomial.funext
  intro y
  simp only [map_mul,eval_X]
  by_cases zero : y (Fin.last n) = 0
  · simp [zero]
  let t := (y (Fin.last n))⁻¹
  have last : (t • y) (Fin.last n) = 1 := inv_mul_cancel₀ zero
  have eq := agree (Fin.init (t • y))
  rw [← last,Fin.snoc_init_self,hf.eval_smul,hh.eval_smul] at eq
  exact congrArg (· * y (Fin.last n)) (mul_left_cancel₀ (pow_ne_zero d (inv_ne_zero zero)) eq)

theorem affineTranslate_cubicTop [Infinite k] (v : Vec k n) {f : Poly k n} (deg : f.totalDegree = 3) :
    homogeneousComponent 3 (affineTranslate v f) = homogeneousComponent 3 f := by
  let p := affineTranslate v f
  have eq : affineCubicClosure p 1 0 = affineCubicClosure f 1 v := by
    apply homogeneous_ext_affineChart (affineCubicClosure_homogeneous ..) (affineCubicClosure_homogeneous ..)
    intro x
    have a := affineCubicClosure_point p ((affineTranslate_degree v f).trans deg) 1 0 x
    have b := affineCubicClosure_point f deg 1 v (x+v)
    simp only [p,sub_zero,one_pow,one_mul,add_sub_cancel_right,Fin.append_right_eq_snoc,affineTranslate_eval] at a b
    exact a.trans b.symm
  have atInfinity := congrArg (freezeTrailing (0 : Vec k 1)) eq
  simpa only [affineCubicClosure_boundary,one_pow,map_one,one_mul,p] using atInfinity

/-- Over the geometric field, a common projective zero of the quadratic
and cubic parts would put a whole affine line in an irreducible cubic. -/
theorem singularBinaryParts_noCommon [IsAlgClosed k] {Q G : Poly k 2}
    (hq : Q.IsHomogeneous 2) (hg : G.IsHomogeneous 3)
    (irr : Irreducible (Q+G)) (deg : (Q+G).totalDegree = 3) :
    ∀ d : Vec k 2, eval d Q = 0 → eval d G = 0 → d = 0 := by
  intro d q g
  by_contra nd
  have van (x : Vec k 2) (hx : x ∈ k ∙ d) : eval x (Q+G) = 0 := by
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp only [map_add,hq.eval_smul,hg.eval_smul,q,g,mul_zero,add_zero]
  obtain ⟨L,one,prime,dvd,_⟩ := hyperplaneFactor (n := 1) (k ∙ d) (finrank_span_singleton nd) (Q+G) van
  have le := totalDegree_le_of_dvd_of_isDomain (prime.irreducible.associated_of_dvd irr dvd).symm.dvd prime.ne_zero
  omega

/-- All terms of degree below two vanish after centering at an affine
singularity. The quadratic and cubic pieces live over the point's field. -/
theorem singularAffineCubic_parts {f : Poly k n} (deg : f.totalDegree = 3)
    {v : Vec k n} (hv : v ∈ singularCone f) :
    let p := affineTranslate v f
    p = homogeneousComponent 2 p + homogeneousComponent 3 p := by
  let p := affineTranslate v f
  have inPow := (pointOrder_two_iff_singular f v).mpr hv
  have small := (mem_pow_idealOfVars_iff' 2 p).mp inPow
  have pd : p.totalDegree = 3 := (affineTranslate_degree v f).trans deg
  have zero (i : ℕ) (hi : i < 2) : homogeneousComponent i p = 0 := by
    apply homogeneousComponent_eq_zero'
    intro m hm eq
    exact mem_support_iff.mp hm (small m (eq ▸ hi))
  have h := sum_homogeneousComponent p
  rw [pd] at h
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero 0 (by decide),zero 1 (by decide),zero_add] using h.symm

/-- Projection from an affine singularity of an absolutely irreducible
plane cubic has no geometric base direction. This holds in every characteristic. -/
theorem singularPlaneCubic_directions {f : Poly k 2} (deg : f.totalDegree = 3)
    (irr : Irreducible (geometric f)) {v : Vec k 2} (hv : v ∈ singularCone f) :
    let p := affineTranslate v f
    let Q := homogeneousComponent 2 p
    let G := homogeneousComponent 3 p
    (∀ d : Vec (Alg k) 2, eval d (geometric Q) = 0 → eval d (geometric G) = 0 → d = 0) ∧
      ∀ d : Vec k 2, eval d Q = 0 → eval d G = 0 → d = 0 := by
  intro p Q G
  let ι := algebraMap k (Alg k)
  have parts : p = Q+G := singularAffineCubic_parts deg hv
  have gp : geometric p = geometric Q + geometric G := (congrArg (MvPolynomial.map ι) parts).trans (map_add ..)
  have ip : Irreducible (geometric p) := by
    change Irreducible (MvPolynomial.map ι (affineTranslate v f))
    rw [affineTranslate_map]; exact affineTranslate_irreducible irr _
  have gd : (geometric p).totalDegree = 3 := by
    change (MvPolynomial.map ι p).totalDegree = 3
    simpa only [totalDegree,support_map_of_injective p ι.injective] using (affineTranslate_degree v f).trans deg
  have common := singularBinaryParts_noCommon ((homogeneousComponent_mem 2 p).map ι)
    ((homogeneousComponent_mem 3 p).map ι) (gp ▸ ip) (gp ▸ gd)
  refine ⟨common,fun d q g ↦ ?_⟩
  have z := common (ι ∘ d) ((MvPolynomial.map_eval ι d Q).symm.trans ((congrArg ι q).trans (map_zero _)))
    ((MvPolynomial.map_eval ι d G).symm.trans ((congrArg ι g).trans (map_zero _)))
  exact funext fun i ↦ ι.injective ((congrFun z i).trans (map_zero ι).symm)

/-- A second affine singularity would give a common zero of both binary
parts by the Euler identities of weights two and three. -/
theorem singularPlaneCubic_subsingleton [IsAlgClosed k] {f : Poly k 2}
    (deg : f.totalDegree = 3) (irr : Irreducible f) : (singularCone f).Subsingleton := by
  intro v hv x hx
  let p := affineTranslate v f
  let Q := homogeneousComponent 2 p
  let G := homogeneousComponent 3 p
  have parts : p = Q+G := singularAffineCubic_parts deg hv
  let d := x-v
  have vanish : eval d p = 0 := by simpa only [p,d,affineTranslate_eval,sub_add_cancel] using hx.1
  have deriv (i) : eval d (pderiv i p) = 0 := by
    simpa only [p,d,affineTranslate_pderiv,affineTranslate_eval,sub_add_cancel] using hx.2 i
  have euler {h : ℕ} {F : Poly k 2} (hf : F.IsHomogeneous h) :
      (∑ i, d i * eval d (pderiv i F)) = (h:k) * eval d F := by
    simpa only [map_sum,map_mul,eval_X,nsmul_eq_mul,map_natCast] using congrArg (eval d) hf.sum_X_mul_pderiv
  have sum : (∑ i, d i * eval d (pderiv i (Q+G))) = 0 := by simp only [← parts,deriv,mul_zero,Finset.sum_const_zero]
  simp only [map_add,mul_add,Finset.sum_add_distrib,euler (homogeneousComponent_mem 2 p),
    euler (homogeneousComponent_mem 3 p),Q,G,Nat.cast_ofNat] at sum
  rw [parts,map_add] at vanish
  have nog := singularBinaryParts_noCommon (homogeneousComponent_mem 2 p) (homogeneousComponent_mem 3 p)
    (parts ▸ affineTranslate_irreducible irr v) (parts ▸ (affineTranslate_degree v f).trans deg)
  have e : d = 0 := nog d (by dsimp only [Q,G] at vanish ⊢; linear_combination 3*vanish - sum)
    (by dsimp only [Q,G] at vanish ⊢; linear_combination sum - 2*vanish)
  exact (sub_eq_zero.mp e).symm

def singularCubicParameters {R : Type*} [CommRing R] (v : Vec R 2) (Q G : Poly R 2) : Fin 3 → Poly R 2 :=
  Fin.snoc (fun i ↦ C (v i)*G - X i*Q) G

theorem singularCubicParameters_homogeneous {Q G : Poly k 2} (hq : Q.IsHomogeneous 2)
    (hg : G.IsHomogeneous 3) (v : Vec k 2) (i : Fin 3) :
    (singularCubicParameters v Q G i).IsHomogeneous 3 := by
  cases i using Fin.lastCases with
  | last => rwa [singularCubicParameters,Fin.snoc_last]
  | cast j =>
    rw [singularCubicParameters,Fin.snoc_castSucc]
    exact (hg.C_mul _).sub ((isHomogeneous_X k j).mul hq)

theorem singularCubicParameters_baseFree (v : Vec k 2) (Q G : Poly k 2)
    (common : ∀ d : Vec (Alg k) 2, eval d (geometric Q) = 0 → eval d (geometric G) = 0 → d = 0)
    (p : Point (Alg k) 2) : ∃ i, eval p.rep (geometric (singularCubicParameters v Q G i)) ≠ 0 := by
  by_contra! all
  have zeroG := all (Fin.last 2)
  rw [singularCubicParameters,Fin.snoc_last] at zeroG
  apply p.rep_ne_zero
  apply common _ _ zeroG
  obtain ⟨i,hi⟩ := Function.ne_iff.mp p.rep_ne_zero
  have h := all i.castSucc
  simp only [singularCubicParameters,Fin.snoc_castSucc,geometric,map_sub,map_mul,map_C,map_X,
    eval_C,eval_X] at h
  rw [show eval p.rep (MvPolynomial.map _ G) = 0 from zeroG,mul_zero,zero_sub,neg_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hi

/-- Projective directions away from the node recover the *original*
affine point, so integrality is tested in the original chart. -/
theorem singularCubicParameters_recover {v x : Vec k 2} (nx : x-v ≠ 0)
    {Q G : Poly k 2} (hq : Q.IsHomogeneous 2) (hg : G.IsHomogeneous 3)
    (common : ∀ d : Vec k 2, eval d Q = 0 → eval d G = 0 → d = 0)
    (onCurve : eval (x-v) (Q+G) = 0) :
    let p := Projectivization.mk k (x-v) nx
    let f := singularCubicParameters v Q G
    eval p.rep (f (Fin.last 2)) ≠ 0 ∧
      ∀ i : Fin 2, eval p.rep (f i.castSucc) / eval p.rep (f (Fin.last 2)) = x i := by
  rw [map_add] at onCurve
  obtain ⟨s,rep⟩ := Projectivization.exists_smul_eq_mk_rep k (x-v) nx
  have ng : eval (x-v) G ≠ 0 := fun z ↦ nx (common _ (by simpa [z] using onCurve) z)
  simp only [singularCubicParameters,Fin.snoc_last,Fin.snoc_castSucc,map_sub,map_mul,eval_C,eval_X,
    ← rep,hq.eval_smul,hg.eval_smul,Pi.smul_apply,Units.smul_def,smul_eq_mul]
  refine ⟨mul_ne_zero (pow_ne_zero _ s.ne_zero) ng,?_⟩
  intro i
  rw [div_eq_iff (mul_ne_zero (pow_ne_zero _ s.ne_zero) ng),Pi.sub_apply,eq_neg_of_add_eq_zero_left onCurve]
  ring

end DimensionGrowth
