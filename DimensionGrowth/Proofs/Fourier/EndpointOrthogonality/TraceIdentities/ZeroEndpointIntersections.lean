/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.ZeroCentreFiniteBase

/-! Two vanishing endpoint outputs on a finite projective base. Distinct
radial lines meet a translate in at most one point unless the displacement
is already on a base line. Both original scalars remain free. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {t f : ℕ}

/-- The affine common zero set is the union of the radial lines of a
finite projective base, with the origin included even if the base is empty. -/
theorem normalForms_finiteBase_directions (M : NormalForms k t f) (finite : M.base.Finite) :
    ∃ R : Finset (Vec k t), ∀ x, M.mapValue x = 0 ↔ ∃ w ∈ R, x ∈ k ∙ w := by
  classical
  let S := insert (0 : Vec k t) (Projectivization.rep '' M.base)
  have small : S.Finite := (finite.image _).insert _
  refine ⟨small.toFinset,fun x ↦ ⟨fun hx ↦ ?_,?_⟩⟩
  · by_cases zero : x = 0
    · subst x
      exact ⟨0,small.mem_toFinset.mpr (Set.mem_insert ..),Submodule.zero_mem _⟩
    let P := Projectivization.mk k x zero
    obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep k x zero
    have rep : (a:k) • x = P.rep := ha
    have onBase : P ∈ M.base := by
      change M.mapValue P.rep = 0
      rw [←rep]
      funext i
      change eval ((a:k) • x) (M.outputs i) = 0
      rw [(M.quadratic i).eval_smul,show eval x (M.outputs i) = 0 from congrFun hx i,mul_zero]
    refine ⟨P.rep,small.mem_toFinset.mpr (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ onBase)),
      Submodule.mem_span_singleton.mpr ⟨(a:k)⁻¹,?_⟩⟩
    rw [←rep,smul_smul,inv_mul_cancel₀ a.ne_zero,one_smul]
  · rintro ⟨w,hw,hx⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    have root : M.mapValue w = 0 := by
      rcases small.mem_toFinset.mp hw with rfl | ⟨P,hP,rfl⟩
      · funext i
        change eval 0 (M.outputs i) = 0
        rw [eval_zero]
        exact (M.quadratic i).coeff_eq_zero (d := 0) (by simp)
      · exact hP
    funext i
    change eval (a • w) (M.outputs i) = 0
    rw [(M.quadratic i).eval_smul,show eval w (M.outputs i) = 0 from congrFun root i,mul_zero]

/-- A displacement outside the affine base leaves only finitely many
pairs of base points separated by it. -/
theorem normalForms_finiteBase_translatedZeros (M : NormalForms k t f) (finite : M.base.Finite)
    (p : Vec k t) (outside : M.mapValue p ≠ 0) :
    {x : Vec k t | M.mapValue x = 0 ∧ M.mapValue (x+p) = 0}.Finite := by
  classical
  obtain ⟨R,cover⟩ := normalForms_finiteBase_directions M finite
  let pair (u v : R) := {x : Vec k t | x ∈ k ∙ (u:Vec k t) ∧ x+p ∈ k ∙ (v:Vec k t)}
  have small (u v : R) : (pair u v).Subsingleton := by
    intro x hx y hy
    let U : Submodule k (Vec k t) := k ∙ (u:Vec k t)
    let V : Submodule k (Vec k t) := k ∙ (v:Vec k t)
    by_cases member : (v : Vec k t) ∈ U
    · have le : V ≤ U := (Submodule.span_singleton_le_iff_mem _ _).mpr member
      have hp : p ∈ U := by simpa only [add_sub_cancel_left] using U.sub_mem (le hx.2) hx.1
      exact (outside ((cover p).mpr ⟨u,u.property,hp⟩)).elim
    have dis : Disjoint U V := Submodule.disjoint_span_singleton_of_notMem member
    have dv : x-y ∈ V := by
      have h : (x+p)-(y+p) ∈ V := V.sub_mem hx.2 hy.2
      rwa [add_sub_add_right_eq_sub] at h
    have diff : x-y ∈ (U ⊓ V : Submodule k (Vec k t)) := ⟨U.sub_mem hx.1 hy.1,dv⟩
    exact sub_eq_zero.mp ((Submodule.mem_bot k).mp (dis.eq_bot ▸ diff))
  have total : (⋃ u : R, ⋃ v : R, pair u v).Finite :=
    Set.finite_iUnion fun u ↦ Set.finite_iUnion fun v ↦ (small u v).finite
  apply total.subset
  rintro x ⟨hx,hy⟩
  obtain ⟨u,hu,xu⟩ := (cover x).mp hx
  obtain ⟨v,hv,yv⟩ := (cover (x+p)).mp hy
  exact Set.mem_iUnion.mpr ⟨⟨u,hu⟩,Set.mem_iUnion.mpr ⟨⟨v,hv⟩,xu,yv⟩⟩

/-- The part of the unmasked nonopposite incidence with both endpoints
on the base. Its scalar equation reduces to v=0. -/
def twoZeroEndpointsFiber (M : NormalForms k t f) (p : Vec k t) (v : Vec k f) : Set (Vec k (t+2)) :=
  {z | let a : Vec k 2 := back z
       a 0*a 1*(a 0+a 1) ≠ 0 ∧ M.mapValue (front z) = 0 ∧ M.mapValue (front z+p) = 0 ∧ v = 0}

private theorem twoZeroEndpoints_dimension (M : NormalForms k t f) (p : Vec k t) (v : Vec k f)
    {d : ℕ} (dim : dimAtMost {x | M.mapValue x = 0 ∧ M.mapValue (x+p) = 0} d) :
    dimAtMost (twoZeroEndpointsFiber M p v) ((d+2:ℕ):ℤ) := by
  let S := {x | M.mapValue x = 0 ∧ M.mapValue (x+p) = 0}
  apply dimAtMost_of_affineDim_le
  have sub : twoZeroEndpointsFiber M p v ⊆ parametrizedImage S (X : Fin (t+2) → Poly k (t+2)) := by
    intro z hz
    exact ⟨front z,⟨hz.2.1,hz.2.2.1⟩,back z,by simpa only [eval_X] using
      (show Fin.append (front z : Vec k t) (back z : Vec k 2) = z from Fin.append_castAdd_natAdd)⟩
  exact (affineDim_mono sub).trans ((parametrizedImage_dimension S _).trans
    (by simpa only [Nat.cast_add,Nat.cast_ofNat] using add_le_add_left (affineDim_le_of_dimAtMost dim) (2:WithBot ℕ∞)))

/-- At two zero endpoints, dimension three requires v=0 and p on the
affine base. For four normals this costs f+3 in the original parameters. -/
theorem finiteBase_twoZeroEndpoints [Infinite k] (M : NormalForms k t f) (finite : M.base.Finite) :
    (∀ p v, dimAtMost (twoZeroEndpointsFiber M p v) 3) ∧
    codimAtLeast {z : Vec k (t+f) | affineDim (twoZeroEndpointsFiber M (front z) (back z)) = 3} (t+f-1) := by
  have fibre := normalForms_finiteBase_zeroFiber_dimAtMost M finite
  refine ⟨fun p v ↦ twoZeroEndpoints_dimension M p v (d := 1)
    (dimAtMost_subset (fun _ h ↦ h.1) fibre),?_⟩
  let S := {z : Vec k (t+f) | affineDim (twoZeroEndpointsFiber M (front z) (back z)) = 3}
  have sub : S ⊆ {z : Vec k (t+f) | M.mapValue (front z) = 0 ∧ (back z : Vec k f) = 0} := by
    intro z hz
    change affineDim (twoZeroEndpointsFiber M (front z) (back z)) = 3 at hz
    constructor
    · by_contra out
      have small := dimAtMost_zero_of_finite (normalForms_finiteBase_translatedZeros M finite (front z) out)
      have dim := affineDim_le_of_dimAtMost (d := 2) (twoZeroEndpoints_dimension M _ (back z) (d := 0) small)
      rw [hz] at dim
      norm_num at dim
    · by_contra nv
      have empty : twoZeroEndpointsFiber M (front z) (back z) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ nv hx.2.2.2
      rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at hz
      exact WithBot.bot_ne_coe hz
  obtain empty | ⟨le,dim⟩ := zeroFrequencyBase_codim M 1 fibre
  · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ sub))
  · exact Or.inr ⟨le,(affineDim_mono sub).trans dim⟩

end DimensionGrowth
