/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreBinaryFibres
import DimensionGrowth.Proofs.Arithmetic.Divisibility.DilationPrimeAvoidance
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! Counts for the actual normal centres permitted by the radical Fourier equation at a fixed
nonopposite scalar pair in the count for pencils regular modulo the common radical. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] [Fintype k] {N : ℕ}

@[expose] def regularDirection (P : Pencil k N) (t : Vec k 2) : Prop :=
  (P.matrix t).mulVecLin.ker=P.commonRadical ∧ ∃ a∈P.commonRadical,eval t (radicalOutput P a)≠0

omit [Fintype k] in
theorem regularDirection_mask (P : Pencil k N) :
    {x : Vec k (N+2) | regularDirection P (back (m:=N) x)}=P.regularRadicalMask := by
  ext x
  simp only [Set.mem_ofPred_eq,regularDirection,Pencil.regularRadicalMask,output_eval]

@[expose] def compatibleCentres (P : Pencil k N) (σ : k) (v : Vec k N) : Finset (Vec k 2) :=
  univ.filter fun t ↦ regularDirection P t ∧
    ∀ a∈P.commonRadical,σ*eval t (radicalOutput P a)+dot v a=0

/-- One active quadratic cuts the normal plane by a nonzero polynomial,
for every prescribed frequency on the common radical. -/
theorem compatibleCentres_card_le (P : Pencil k N) {σ : k} (nz : σ≠0) (v : Vec k N) :
    (compatibleCentres P σ v).card≤2*Fintype.card k := by
  classical
  set T := compatibleCentres P σ v
  by_cases empty : T=∅
  · simp [empty]
  obtain ⟨s,hs⟩ := ne_empty_iff_nonempty.mp empty
  obtain ⟨a,ha,live⟩ := (mem_filter.mp hs).2.1.2
  let Q := radicalOutput P a
  let H := MvPolynomial.C σ*Q+MvPolynomial.C (dot v a)
  have hom := output_hom P a
  have origin : eval (0:Vec k 2) Q=0 := by simpa [Q] using hom.eval_smul (0:k) 0
  have atPoint (t : Vec k 2) : eval t H=σ*eval t Q+dot v a := by simp [H]
  have notZero : H≠0 := by
    intro gone
    have z := atPoint 0
    rw [gone,map_zero,origin,mul_zero,zero_add] at z
    have val := atPoint s
    rw [gone,map_zero,←z,add_zero] at val
    exact mul_ne_zero nz live val.symm
  have degree : H.totalDegree≤2 :=
    (totalDegree_add ..).trans (max_le (hom.C_mul σ).totalDegree_le (by simp))
  let Z := univ.filter fun t : Vec k 2 ↦ eval t H=0
  have sub : T⊆Z := fun t ht ↦ mem_filter.mpr ⟨mem_univ _,(atPoint t).trans ((mem_filter.mp ht).2.2 a ha)⟩
  have bound := injectiveGrid_zeroCount (n:=1) (id : k → k) Function.injective_id rfl Fintype.card_pos H notZero
  exact (card_le_card sub).trans ((by simpa [Z] using bound : Z.card≤H.totalDegree*Fintype.card k).trans (Nat.mul_le_mul_right _ degree))

/-- Two independent radical outputs cut every admissible nonzero level
to at most four actual centres, even when the quadrics share a root. -/
theorem compatibleCentres_card_four (P : Pencil k N) (two : 2≤finrank k P.commonRadical)
    (ind : ∀ a∈P.commonRadical,a≠0 → radicalOutput P a≠0) {σ : k} (nz : σ≠0) (v : Vec k N) :
    (compatibleCentres P σ v).card≤4 := by
  classical
  let A := P.commonRadical
  let M := (Fintype.linearCombination k P.b).comp A.subtype
  have read (a : A) : M a=radicalOutput P a := by
    simp [M,radicalOutput,Fintype.linearCombination_apply]
  have injective : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro a ha
    apply Subtype.ext
    by_contra ne
    exact ind a a.property ne ((read a).symm.trans (LinearMap.mem_ker.mp ha))
  let e := (Fintype.equivFin A).symm
  let Q i := M (e i)
  let y i := -dot v ((e i):Vec k N)/σ
  have same : Set.range Q=(M.range : Set (Poly k 2)) := by
    ext g
    exact ⟨fun ⟨i,eq⟩ ↦ ⟨e i,eq⟩,fun ⟨a,eq⟩ ↦ ⟨e.symm a,(congrArg M (e.apply_symm_apply a)).trans eq⟩⟩
  have rank : 2≤finrank k (Submodule.span k (Set.range Q)) := by
    rw [same,Submodule.span_eq,LinearMap.finrank_range_of_inj injective]
    exact two
  have quad (i) : (Q i).IsHomogeneous 2 := by
    dsimp only [Q]
    rw [read]
    exact output_hom P _
  set T := compatibleCentres P σ v
  by_cases empty : T=∅
  · simp [empty]
  obtain ⟨s,hs⟩ := ne_empty_iff_nonempty.mp empty
  have fibre (t) (ht : t∈T) (i) : eval t (Q i)=y i := by
    dsimp only [Q,y]
    rw [read]
    exact (eq_div_iff nz).mpr (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left ((mem_filter.mp ht).2.2 _ (e i).property))
  have nonzero : y≠0 := by
    obtain ⟨a,ha,live⟩ := (mem_filter.mp hs).2.1.2
    let u : A := ⟨a,ha⟩
    have val := fibre s hs (e.symm u)
    change eval s (M (e (e.symm u)))=_ at val
    rw [e.apply_symm_apply,read] at val
    intro gone
    exact live (val.trans (congrFun gone (e.symm u)))
  have bound := (quadricZeroCentre_nonzeroBinaryFibre Q quad rank y nonzero).subset
    (show (T : Set _)⊆{z | ∀ i,eval z (Q i)=y i} from fun t ht ↦ fibre t ht)
  have cap : (T.card:ℝ)≤4 := by simpa only [Set.ncard_coe_finset] using bound.2
  exact_mod_cast cap

end DimensionGrowth.RegularRadical
