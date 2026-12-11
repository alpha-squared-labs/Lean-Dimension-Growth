/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.ZeroCentreFibres

/-! The simultaneous H(p)=v=0 branch. A finite projective base gives
an affine zero level of dimension at most one, including an empty base.
When that affine level is a linear subspace the endpoint masks remove
the branch altogether. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {t f : ℕ}

/-- Finite projective base implies that the affine zero fibre is covered
by finitely many radial lines together with the origin. -/
theorem normalForms_finiteBase_zeroFiber_dimAtMost (M : NormalForms k t f)
    (finite : M.base.Finite) : dimAtMost (M.fiber 0) 1 := by
  classical
  let R := insert (0 : Vec k t) (Projectivization.rep '' M.base)
  have small : R.Finite := (finite.image _).insert _
  let G (i : Fin t) : Poly k (t+1) := X ((0:Fin 1).natAdd t)*X (i.castAdd 1)
  have cover : M.fiber 0 ⊆ parametrizedImage R G := by
    intro x hx
    by_cases nx : x = 0
    · subst x
      exact ⟨0,Set.mem_insert ..,0,by funext i; simp [G]⟩
    let P := Projectivization.mk k x nx
    obtain ⟨s,hs⟩ := Projectivization.exists_smul_eq_mk_rep k x nx
    have eq : s • x = P.rep := hs
    have zero : M.mapValue x = 0 := hx
    have point : P ∈ M.base := by
      change M.mapValue P.rep = 0
      rw [←eq,Units.smul_def]
      funext i
      change eval _ (M.outputs i) = 0
      rw [(M.quadratic i).eval_smul,show eval x (M.outputs i) = 0 from congrFun zero i,mul_zero]
    refine ⟨P.rep,Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ point),fun _ ↦ (s: k)⁻¹,?_⟩
    funext i
    simp only [G,map_mul,eval_X,Fin.append_right,Fin.append_left,←eq,Units.smul_def,Pi.smul_apply,smul_eq_mul,
      inv_mul_cancel_left₀ s.ne_zero]
  apply dimAtMost_of_affineDim_le
  exact (affineDim_mono cover).trans ((parametrizedImage_dimension R G).trans
    (by simpa using add_le_add_left (affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite small)) (1:WithBot ℕ∞)))

/-- When the displacement itself is on the base, a zero centre forces
the entire normal output frequency to be zero. -/
theorem zeroCentre_zeroDisplacement_output (M : NormalForms k t f) (p : Vec k t) (v : Vec k f)
    (hp : M.mapValue p = 0) (ex : (zeroCentreEndpointFiber M p v).Nonempty) : v = 0 := by
  obtain ⟨z,hz⟩ := ex
  simpa only [hp,smul_zero] using zeroCentre_proportional M p v hz

/-- The embedded affine base at zero frequency costs t+f-d parameters. -/
theorem zeroFrequencyBase_codim [Infinite k] (M : NormalForms k t f) (d : ℕ)
    (hd : dimAtMost (M.fiber 0) d) :
    codimAtLeast {z : Vec k (t+f) | M.mapValue (front z) = 0 ∧ (back z : Vec k f) = 0} (t+f-d) := by
  let S := {z : Vec k (t+f) | M.mapValue (front z) = 0 ∧ (back z : Vec k f) = 0}
  let G : Fin (t+f) → Poly k (t+0) := Fin.append (fun i ↦ X (i.castAdd 0)) (fun _ ↦ 0)
  have sub : S ⊆ parametrizedImage (M.fiber 0) G := by
    rintro z ⟨root,zero⟩
    refine ⟨front z,root,Fin.elim0,?_⟩
    funext i
    cases i using Fin.addCases with
    | left i => simp [G,front]
    | right i =>
      change eval _ (G (i.natAdd t)) = back z i
      rw [zero]
      simp [G]
  refine Or.inr ⟨by omega,?_⟩
  by_cases le : d ≤ t+f
  · rw [show t+f-(t+f-d) = d by omega]
    exact (affineDim_mono sub).trans ((parametrizedImage_dimension (M.fiber 0) G).trans
      (by simpa only [Nat.cast_zero,add_zero] using affineDim_le_of_dimAtMost hd))
  · rw [show t+f-(t+f-d) = t+f by omega]
    exact (affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ (t+f))

/-- The actual (p,v) above a zero displacement output belong to the
embedded original affine base. -/
theorem zeroCentre_zeroDisplacement_codim [Infinite k] (M : NormalForms k t f) (d : ℕ)
    (hd : dimAtMost (M.fiber 0) d) :
    codimAtLeast {z : Vec k (t+f) | M.mapValue (front z) = 0 ∧
      (zeroCentreEndpointFiber M (front z) (back z)).Nonempty} (t+f-d) := by
  let T := {z : Vec k (t+f) | M.mapValue (front z) = 0 ∧ (back z : Vec k f) = 0}
  have sub : {z : Vec k (t+f) | M.mapValue (front z) = 0 ∧
      (zeroCentreEndpointFiber M (front z) (back z)).Nonempty} ⊆ T := fun _ hz ↦
    ⟨hz.1,zeroCentre_zeroDisplacement_output M _ _ hz.1 hz.2⟩
  obtain empty | ⟨le,dim⟩ := zeroFrequencyBase_codim M d hd
  · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ sub))
  · exact Or.inr ⟨le,(affineDim_mono sub).trans dim⟩

/-- A finite projective base gives dimension at most three and
codimension at least t+f-1 on the simultaneous H(p)=v=0 branch. -/
theorem zeroCentre_finiteBase [IsAlgClosed k] (M : NormalForms k t f) (finite : M.base.Finite) :
    (∀ p v, dimAtMost (zeroCentreEndpointFiber M p v) 3) ∧
    (∀ p v, M.mapValue p ≠ 0 → dimAtMost (zeroCentreEndpointFiber M p v) 2) ∧
    codimAtLeast {z : Vec k (t+f) | M.mapValue (front z) = 0 ∧
      (zeroCentreEndpointFiber M (front z) (back z)).Nonempty} (t+f-1) := by
  have hd := normalForms_finiteBase_zeroFiber_dimAtMost M finite
  exact ⟨fun p v ↦ zeroCentreEndpointFiber_freeU_dimAtMost M p v 1 hd,
    fun p v hp ↦ zeroCentreEndpointFiber_fixedU_dimAtMost M p v 1 hp hd,
    zeroCentre_zeroDisplacement_codim M 1 hd⟩

/-- In particular the dimension-three zero-centre locus for a finite
projective base costs t+f-1 conditions; for t=4 this is f+3. -/
theorem zeroCentre_finiteBase_threeDimensional_codim [IsAlgClosed k] (M : NormalForms k t f)
    (finite : M.base.Finite) :
    codimAtLeast {z : Vec k (t+f) | affineDim (zeroCentreEndpointFiber M (front z) (back z)) = 3}
      (t+f-1) := by
  obtain ⟨_,small,base⟩ := zeroCentre_finiteBase M finite
  let S := {z : Vec k (t+f) | affineDim (zeroCentreEndpointFiber M (front z) (back z)) = 3}
  have sub : S ⊆ {z : Vec k (t+f) | M.mapValue (front z) = 0 ∧
      (zeroCentreEndpointFiber M (front z) (back z)).Nonempty} := by
    intro z hz
    change affineDim (zeroCentreEndpointFiber M (front z) (back z)) = 3 at hz
    constructor
    · by_contra ne
      have dim := affineDim_le_of_dimAtMost (d := 2) (small (front z) (back z) ne)
      rw [hz] at dim
      norm_num at dim
    · rcases (zeroCentreEndpointFiber M (front z) (back z)).eq_empty_or_nonempty with e | h
      · rw [e,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at hz
        exact (WithBot.bot_ne_coe hz).elim
      · exact h
  rcases base with empty | ⟨le,hd⟩
  · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ sub))
  · exact Or.inr ⟨le,(affineDim_mono sub).trans hd⟩

theorem zeroCentre_origin_empty (M : NormalForms k t f) (v : Vec k f) :
    zeroCentreEndpointFiber M 0 v = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have h := zeroCentre_clearedValue M 0 v hz
  have ns : (back z 0 : k)+back z 1 ≠ 0 := right_ne_zero_of_mul hz.1.1
  simp only [smul_zero,add_zero] at h
  apply hz.1.2.1
  funext i
  have value := congrFun h i
  change eval _ (M.outputs i) = 0 at value
  rw [(M.quadratic i).eval_smul] at value
  exact (mul_eq_zero.mp value).resolve_left (pow_ne_zero 2 ns)

/-- If the common zero set is itself linear, the original nonzero
endpoint condition eliminates every zero centre above H(p)=0. -/
theorem zeroCentre_linearBase_empty (M : NormalForms k t f) (V : Submodule k (Vec k t))
    (base : M.fiber 0 = (V : Set _)) (p : Vec k t) (v : Vec k f) (hp : M.mapValue p = 0) :
    zeroCentreEndpointFiber M p v = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  let b := back z 0
  let r := back z 1
  let x := front z
  have ns : b+r ≠ 0 := right_ne_zero_of_mul hz.1.1
  have inV (a : Vec k t) : M.mapValue a = 0 ↔ a ∈ V := by
    change a ∈ M.fiber 0 ↔ a ∈ (V : Set _)
    rw [base]
  have pp : p ∈ V := (inV p).mp hp
  have centre : (b+r) • x+r • p ∈ V := (inV _).mp (zeroCentre_clearedValue M p v hz)
  have h : (b+r) • x ∈ V := by simpa only [add_sub_cancel_right] using V.sub_mem centre (V.smul_mem r pp)
  have hx : x ∈ V := by simpa only [smul_smul,inv_mul_cancel₀ ns,one_smul] using V.smul_mem (b+r)⁻¹ h
  exact hz.1.2.1 ((inV x).mpr hx)

end DimensionGrowth
