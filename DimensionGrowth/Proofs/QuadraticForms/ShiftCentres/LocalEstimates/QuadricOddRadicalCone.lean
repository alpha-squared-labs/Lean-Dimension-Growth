/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOddRadicalRay
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricRadicalProjectiveRays

/-! A spatial zero level has at most four times q rational directions.
The odd quadratic-character sum on each live direction saves a half power
while retaining both translated endpoint tests. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

def quadricRadicalZeroLevel {k : Type} [Field k] {N : ℕ} (M : Mat k N)
    (B : Fin N → Poly k 3) (t : Vec k 3) : Prop :=
  ∀ c : M.mulVecLin.ker,eval t (quadricRadicalOutputMap M B c)=0

theorem quadricOddRadical_zeroCone (N : ℕ) :
    ∃ (A : ℝ) (p₀ : ℕ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k (N+3)) (M : Mat k N),M.IsSymm → M.rank<N → Odd M.rank →
      ∀ (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
      ∀ (C : Poly k 3), C.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z C) x t) →
      ∀ (σ : k),σ≠0 → ∀ (u w : k) (v : Vec k N) (l : Vec k 3) (ψ : AddChar k ℂ),ψ≠1 →
      ‖∑ t : Vec k 3,if (t 0≠0 ∧ quadricRadicalZeroLevel M B t) ∧ (t 0+u≠0 ∧ t 0+w≠0) then
        quadricCentredRay F ψ σ v l t else 0‖≤ A*residueSize k^((N:ℝ)-M.rank/2+3/2) := by
  obtain ⟨A,p,pa,ray⟩ := quadricOddRadical_maskedRay N
  refine ⟨4*A,p,by positivity,?_⟩
  intro k _ _ char F M sym sing odd B bh ess C ch model σ nσ u w v l ψ nt
  let Z := quadricRadicalZeroLevel M B
  let _ := Fintype.ofFinite (Point k 3)
  let G : Finset (Point k 3) := Finset.univ.filter fun γ : Point k 3 ↦ γ.rep 0≠0 ∧ Z γ.rep
  let g (t : Vec k 3) := if (t 0≠0 ∧ Z t) ∧ (t 0+u≠0 ∧ t 0+w≠0) then quadricCentredRay F ψ σ v l t else 0
  let q := residueSize k
  let α := (N:ℝ)-M.rank/2
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have zero : g 0=0 := by simp [g]
  have homogeneous (c : M.mulVecLin.ker) := quadricRadicalOutput_homogeneous M B bh _ ⟨c,rfl⟩
  have cone (t : Vec k 3) (s : k) (h : Z t) : Z (s • t) := by
    intro c
    rw [(homogeneous c).eval_smul,h c,mul_zero]
  have live (t : Vec k 3) (nt : t≠0) (hit : g t≠0) : Projectivization.mk k t nt∈G := by
    have ht : (t 0≠0 ∧ Z t) ∧ (t 0+u≠0 ∧ t 0+w≠0) := by by_contra no;exact hit (ite_eq_right no)
    obtain ⟨s,eq⟩ := Projectivization.exists_smul_eq_mk_rep k t nt
    change (s:k) • t=(Projectivization.mk k t nt).rep at eq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ And.intro (mul_ne_zero s.ne_zero ht.1.1) (cone t s ht.1.2)⟩
  have byRay (γ : Point k 3) (inG : γ∈G) :
      ‖∑ c : k,if c=0 then 0 else g (c • γ.rep)‖≤A*q^(α+1/2) := by
    obtain ⟨nγ,van⟩ := (Finset.mem_filter.mp inG).2
    have bound := ray k char F M sym odd B bh C ch model γ.rep nγ van σ nσ u w v l ψ nt
    apply le_trans _ bound
    apply le_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    by_cases nc : c=0 <;> simp [g,nc,nγ,cone _ c van,smul_eq_mul]
  have rk := quadricRadicalOutput_finrank M B ess
  let V := (quadricRadicalOutputMap M B).range
  obtain ⟨P,⟨a,ea⟩,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show V≠⊥ from fun eq ↦ by change finrank k V+M.rank=N at rk;rw [eq,finrank_bot] at rk;omega)
  have cnt := ternaryQuadric_rayCount P (ea ▸ homogeneous a) nz G (fun γ hg ↦ ea ▸ (Finset.mem_filter.mp hg).2.2 a)
  have size : (G.card:ℝ)≤4*q := by change (G.card:ℝ)≤4*(Fintype.card k:ℝ);exact_mod_cast cnt
  apply (finiteProjective_raySum_bound g G zero live _ byRay).trans
  apply (mul_le_mul_of_nonneg_right size (mul_nonneg pa.le (Real.rpow_nonneg qp.le _))).trans_eq
  change 4*q*(A*q^(α+1/2))=4*A*q^(α+3/2)
  rw [show α+3/2=1+(α+1/2) by ring,Real.rpow_add qp (1:ℝ) (α+1/2),Real.rpow_one]
  ring

end DimensionGrowth
