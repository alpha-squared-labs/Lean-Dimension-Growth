/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicResidueCount
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Summation of the nine-point estimate over the projective residue
classes of a smooth plane cubic. -/

public noncomputable section
open MvPolynomial NumberField Module
namespace DimensionGrowth

/-- Finite-field plane curves of degree δ have at most 2δq projective
points. Each chosen projective point accounts for q-1 affine zeros. -/
theorem finitePlaneCurve_card {k : Type*} [Field k] [Fintype k] {δ : ℕ} (F : Poly k 3)
    (hom : F.IsHomogeneous δ) (nz : F ≠ 0) (S : Finset (Point k 3))
    (on : ∀ y ∈ S, y ∈ hypersurface F) : S.card ≤ 2*δ*Fintype.card k := by
  classical
  let q := Fintype.card k
  have qpos : 0 < q := Fintype.card_pos
  have two : 2 ≤ q := Fintype.one_lt_card
  let Z := Finset.univ.filter (fun v : Vec k 3 ↦ eval v F = 0)
  have small : Z.card*q ≤ δ*q^3 := by
    have h := schwartz_zippel_totalDegree nz (Finset.univ : Finset k)
    have piEq : Fintype.piFinset (fun _ : Fin 3 ↦ (Finset.univ : Finset k)) = Finset.univ := by ext; simp
    rw [piEq,Finset.card_univ,hom.totalDegree nz] at h
    have qp : 0 < (q : ℚ≥0) := by exact_mod_cast qpos
    exact_mod_cast (div_le_div_iff₀ (pow_pos qp _) qp).mp h
  have zbound : Z.card ≤ δ*q^2 := by
    apply le_of_mul_le_mul_right ?_ qpos
    simpa only [pow_succ q 2,mul_assoc] using small
  let lift (z : S × kˣ) : Z := ⟨(z.2:k) • z.1.val.rep,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [hom.eval_smul,show eval z.1.val.rep F = 0 from on _ z.1.property,mul_zero]⟩⟩
  have inj : Function.Injective lift := by
    rintro ⟨x,s⟩ ⟨y,t⟩ eq
    have h : s • x.val.rep = t • y.val.rep := congrArg Subtype.val eq
    have same : x = y := Subtype.ext (by
      rw [← x.val.mk_rep,← y.val.mk_rep]
      apply (Projectivization.mk_eq_mk_iff k ..).mpr
      exact ⟨s⁻¹*t,by rw [mul_smul,← h,inv_smul_smul]⟩)
    subst y
    exact Prod.ext rfl (Units.ext (smul_left_injective k x.val.rep_ne_zero h))
  have count := Fintype.card_le_of_injective lift inj
  rw [Fintype.card_prod,Fintype.card_units,Fintype.card_coe,Fintype.card_coe] at count
  apply le_of_mul_le_mul_right ?_ qpos
  calc
    S.card*q ≤ S.card*(2*(q-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = (S.card*(q-1))*2 := by ring
    _ ≤ (δ*q^2)*2 := Nat.mul_le_mul_right 2 (count.trans zbound)
    _ = 2*δ*q*q := by ring

/-- For integral representatives nonzero at the chosen good prime, the
total count is at most 54 times its norm (six times the norm classes,
nine points per class). This holds over every fixed number field. -/
theorem smoothCubic_goodPrime_card {K k : Type} [Field K] [NumberField K] [Field k] [Fintype k]
    (red : 𝓞 K →+* k) (surj : Function.Surjective red) (hp : RingHom.ker red ≠ ⊥)
    (F : Poly (𝓞 K) 3) (hom : F.IsHomogeneous 3)
    (irr : Irreducible (MvPolynomial.map (algebraMap (𝓞 K) K) F))
    (smoothK : singularCone (MvPolynomial.map (algebraMap (𝓞 K) K) F) ⊆ {0})
    (smooth : singularCone (MvPolynomial.map red F) ⊆ {0})
    (W : Vec ℝ 3) (pos : ∀ i, 0 < W i)
    (budget : (Nat.factorial 9 : ℝ)^finrank ℚ K * (∏ i, W i)^9 < ((RingHom.ker red).absNorm:ℝ)^36)
    (S : Finset (Point K 3)) (x : S → Vec (𝓞 K) 3)
    (lifts : ∀ y, ∃ t : K, t ≠ 0 ∧ (algebraMap (𝓞 K) K) ∘ x y = t • y.val.rep)
    (size : ∀ y i, integralWidth (x y i : K) (W i)) (on : ∀ y, eval (x y) F = 0)
    (primitive : ∀ y, red ∘ x y ≠ 0) : S.card ≤ 54*Fintype.card k := by
  classical
  let H := MvPolynomial.map red F
  have nH : H ≠ 0 := by
    intro eq
    let v : Vec k 3 := Pi.single 0 1
    have hv : v ∈ singularCone H := by simp [eq,singularCone]
    have zero : v = 0 := smooth hv
    exact (one_ne_zero : (1:k) ≠ 0) (by simpa [v] using congrFun zero 0)
  let proj (y : S) := Projectivization.mk k (red ∘ x y) (primitive y)
  let I := Finset.univ.image proj
  have row (y : S) : ∃ s : k, s ≠ 0 ∧ red ∘ x y = s • (proj y).rep := by
    obtain ⟨u,eq⟩ := Projectivization.exists_smul_eq_mk_rep k (red ∘ x y) (primitive y)
    exact ⟨(u⁻¹:kˣ),u⁻¹.ne_zero,by change _ = u⁻¹ • (proj y).rep; rw [← eq,inv_smul_smul]⟩
  have hits (p) (hpI : p ∈ I) : p ∈ hypersurface H := by
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hpI
    obtain ⟨s,ns,eq⟩ := row y
    have h := congrArg red (on y)
    rw [map_eval,eq,(hom.map red).eval_smul,map_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ns)
  have num := finitePlaneCurve_card H (hom.map red) nH I hits
  have counts (p) (hpI : p ∈ I) : (Finset.univ.filter (fun y : S ↦ proj y = p)).card ≤ 9 := by
    let Y := Finset.univ.filter (fun y : S ↦ proj y = p)
    let T := Y.map (Function.Embedding.subtype (· ∈ S))
    let back (v : T) : S := ⟨v.val,by obtain ⟨y,_,h⟩ := Finset.mem_map.mp v.property; exact h ▸ y.property⟩
    have same (v : T) : proj (back v) = p := by
      obtain ⟨y,hy,h⟩ := Finset.mem_map.mp v.property
      have eq : y = back v := Subtype.ext h
      exact eq ▸ (Finset.mem_filter.mp hy).2
    have nonsing : ∃ j, eval p.rep (pderiv j H) ≠ 0 := by
      by_contra! all
      exact p.rep_ne_zero (smooth ⟨hits p hpI,all⟩)
    have h := smoothCubic_residueClass_card red surj hp F hom irr smoothK W pos budget T
      (fun v ↦ x (back v)) (fun v ↦ lifts (back v)) (fun v ↦ size (back v)) (fun v ↦ on (back v))
      p.rep p.rep_ne_zero (fun v ↦ (same v) ▸ row (back v)) nonsing
    simpa only [T,Finset.card_map] using h
  have h := Finset.card_le_mul_card_image (f := proj) Finset.univ 9 counts
  simpa only [Finset.card_univ,Fintype.card_coe,← Nat.mul_assoc] using h.trans (Nat.mul_le_mul_left 9 num)

end DimensionGrowth
