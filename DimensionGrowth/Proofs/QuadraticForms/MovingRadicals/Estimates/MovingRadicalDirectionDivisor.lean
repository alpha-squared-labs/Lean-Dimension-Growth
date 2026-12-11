/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalAugmentedMinor

/-! A bounded refinement fixes the alternative for the quadratic output on
the varying radical. Off the all-directions frequency subspace, one further
homogeneous minor contains every possible direction for a fixed scalar pair. -/
public noncomputable section
open Matrix Module MvPolynomial Submodule Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k] {N r d : ℕ}

@[expose] def eta (P : Pencil k N) (t : Vec k 2) :=
  radicalRestriction (P.matrix t) (fun i ↦ eval t (P.b i))

private def weights (r : ℕ) (d : ℕ) : Fin (r+1) → ℕ := Fin.snoc (fun _ ↦ 1) d

private theorem appendHom {A : Matrix (Fin N) (Fin r) (Poly k 2)} {v : Fin N → Poly k 2}
    {n : Fin r → ℕ} {e : ℕ} (hom : ∀ i j,(A i j).IsHomogeneous (n j)) (vec : ∀ i,(v i).IsHomogeneous e) :
    ∀ i j, (appendColumn A v i j).IsHomogeneous (Fin.snoc (α:=fun _ ↦ ℕ) n e j) := by
  intro i j;cases j using Fin.lastCases <;> simp [appendColumn,hom,vec]

private theorem principalImage (P : Pencil k N) (I : Fin r ↪ Fin N) (t : Vec k 2)
    (rank : (P.matrix t).rank=r) (minor : ((P.matrix t).submatrix I I).det≠0) :
    ((principalColumns P I).map (eval t)).mulVecLin.range=(P.matrix t).mulVecLin.range ∧
    ((principalColumns P I).map (eval t)).rank=r := by
  rw [principalColumns_eval]
  have eq := principalColumnRange _ I rank minor
  exact ⟨eq,by rw [←finrank_range_mulVecLin,eq,finrank_range_mulVecLin,rank]⟩

private theorem activeImage (P : Pencil k N) (I : Fin r ↪ Fin N) (t : Vec k 2)
    (rank : (P.matrix t).rank=r) (minor : ((P.matrix t).submatrix I I).det≠0) :
    let B := (appendColumn (principalColumns P I) P.b).map (eval t)
    B.mulVecLin.range=rayFrequencySpace P t ∧ (B.rank=r+1 ↔ eta P t≠0) := by
  intro B
  obtain ⟨img,rk⟩ := principalImage P I t rank minor
  dsimp only [B]
  rw [appendColumn_map,appendColumn_range,img,appendColumn_fullRank _ _ rk,img]
  exact ⟨rfl,not_congr (radicalRestriction_zero_iff _ ((P.sym₀.smul _).add (P.sym₁.smul _)) _).symm⟩

theorem etaRefinement (P : Pencil k N) (I : Fin r ↪ Fin N) (D : Poly k 2)
    (hom : D.IsHomogeneous d) (nzD : D≠0)
    (chart : ∀ t,eval t D≠0 → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) :
    ∃ e E,d≤e ∧ e≤d+(r+2) ∧ E.IsHomogeneous e ∧ E≠0 ∧ (∀ t,eval t E≠0 → eval t D≠0) ∧
      ((∀ t,eval t E≠0 → eta P t=0) ∨ ∀ t,eval t E≠0 → eta P t≠0) := by
  by_cases any : ∃ p,eval p D≠0 ∧ eta P p≠0
  swap
  · refine ⟨d,D,le_rfl,by omega,hom,nzD,fun _ h ↦ h,Or.inl ?_⟩
    intro t on;by_contra nz;exact any ⟨t,on,nz⟩
  obtain ⟨p,on,hit⟩ := any
  let B := appendColumn (principalColumns P I) P.b
  have val (t : Vec k 2) (good : eval t D≠0) := activeImage P I t (chart t good).1 (chart t good).2
  obtain ⟨M,hM,atP,live⟩ := augmentedMinor B (weights r 2)
    (appendHom (n:=fun _ ↦ 1) (principalColumns_hom P I) P.bquad) p ((val p on).2.mpr hit)
  have degree : ∑ j,weights r 2 j=r+2 := by rw [Fin.sum_univ_castSucc];simp [weights]
  have h := hom.mul (degree ▸ hM)
  have nzM : M≠0 := fun z ↦ atP (by rw [z,map_zero])
  refine ⟨_,D*M,by omega,le_rfl,h,mul_ne_zero nzD nzM,
    fun t ht ↦ left_ne_zero_of_mul (by simpa only [map_mul] using ht),Or.inr ?_⟩
  intro t ht
  rw [map_mul,mul_ne_zero_iff] at ht
  exact (val t ht.1).2.mp (live t ht.2)

/-- For a frequency outside the all-directions space, the possible
directions lie among the zeros of a single nonzero form of degree at most
r+2, whether the radical twist vanishes or is everywhere active. -/
theorem frequencyDirectionDivisor (P : Pencil k N) (I : Fin r ↪ Fin N) (keep : Vec k 2 → Prop)
    (chart : ∀ t,keep t → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0)
    (type : (∀ t,keep t → eta P t=0) ∨ ∀ t,keep t → eta P t≠0) (ν : Vec k N)
    (out : ν∉curveFrequencySpace P keep) :
    ∃ e G,e≤r+2 ∧ G.IsHomogeneous e ∧ G≠0 ∧ ∀ t,keep t → ν∈rayFrequencySpace P t → eval t G=0 := by
  obtain ⟨p,on,miss⟩ : ∃ p,keep p ∧ ν∉rayFrequencySpace P p := by
    by_contra! every
    apply out
    rw [curveFrequencySpace,Submodule.mem_iInf]
    exact fun t ↦ every t.val t.property
  let first := principalColumns P I
  let extra := appendColumn first P.b
  let last (i : Fin N) := (C (ν i) : Poly k 2)
  have evalLast (t : Vec k 2) : (eval t) ∘ last=ν := funext fun i ↦ eval_C (ν i)
  have lastHom (i) : (last i).IsHomogeneous 0 := isHomogeneous_C _ _
  have finish {s : ℕ} (A : Matrix (Fin N) (Fin s) (Poly k 2)) (n : Fin s → ℕ)
      (hom : ∀ i j,(A i j).IsHomogeneous (n j)) (degree : ∑ j,n j≤r+2)
      (image : ∀ t,keep t → (A.map (eval t)).mulVecLin.range=rayFrequencySpace P t ∧ (A.map (eval t)).rank=s) :
      ∃ e G,e≤r+2 ∧ G.IsHomogeneous e ∧ G≠0 ∧ ∀ t,keep t → ν∈rayFrequencySpace P t → eval t G=0 := by
    let B := appendColumn A last
    have value (t) (good : keep t) : (B.map (eval t)).rank=s+1 ↔ ν∉rayFrequencySpace P t := by
      rw [show B=appendColumn A last from rfl,appendColumn_map,evalLast,appendColumn_fullRank _ _ (image t good).2,(image t good).1]
    obtain ⟨G,hG,atP,live⟩ := augmentedMinor B (Fin.snoc (α:=fun _ ↦ ℕ) n 0) (appendHom hom lastHom) p ((value p on).mpr miss)
    have upper : (∑ j,Fin.snoc (α:=fun _ ↦ ℕ) n 0 j)≤r+2 := by rw [Fin.sum_univ_castSucc];simpa using degree
    refine ⟨_,G,upper,hG,fun eq ↦ atP (by rw [eq,map_zero]),?_⟩
    intro t good inside;by_contra nz;exact (value t good).mp (live t nz) inside
  rcases type with empty|active
  · apply finish first (fun _ ↦ 1) (principalColumns_hom P I) (by simp)
    intro t good
    obtain ⟨img,rk⟩ := principalImage P I t (chart t good).1 (chart t good).2
    have mem := (radicalRestriction_zero_iff _ ((P.sym₀.smul _).add (P.sym₁.smul _)) _).mp (empty t good)
    have eq : rayFrequencySpace P t=(P.matrix t).mulVecLin.range := sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr mem)
    exact ⟨img.trans eq.symm,rk⟩
  · apply finish extra (weights r 2) (appendHom (n:=fun _ ↦ 1) (principalColumns_hom P I) P.bquad)
      (by rw [Fin.sum_univ_castSucc];simp [weights])
    intro t good
    have v := activeImage P I t (chart t good).1 (chart t good).2
    exact ⟨v.1,v.2.mpr (active t good)⟩

end DimensionGrowth.MovingRadical
