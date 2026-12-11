/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericCentre
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayRankRows
import DimensionGrowth.Proofs.Arithmetic.Divisibility.DilationPrimeAvoidance
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Summation over the actual ranks of a binary pencil in a prescribed
set of normal centres. A single nonzero radical quadratic cuts every
frequency level even when that level contains a zero-output direction. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open MovingRadical RegularRadical

theorem pencil_commonRadical_finrank_of_output {k : Type} [Field k] {m : ℕ} (P : Pencil k m)
    (ind : ∀ a∈P.commonRadical,a≠0 → radicalOutput P a≠0) : finrank k P.commonRadical≤3 := by
  let W := homogeneousSubmodule (Fin 2) k 2
  let L := (Fintype.linearCombination k (fun i : Fin m ↦ (⟨P.b i,P.bquad i⟩ : W))).comp P.commonRadical.subtype
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro a ha
    apply Subtype.ext
    by_contra ne
    apply ind a a.property ne
    simpa only [L,LinearMap.comp_apply,Submodule.subtype_apply,Fintype.linearCombination_apply,Submodule.coe_sum,
      Submodule.coe_smul_of_tower,Submodule.coe_zero,radicalOutput] using congrArg Subtype.val (LinearMap.mem_ker.mp ha)
  have dimW : finrank k W=3 := by
    rw [show W=homogeneousSubmodule (Fin 2) k 2 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
      Fintype.card_fin,Nat.multichoose_eq];decide
  exact L.finrank_le_finrank_of_injective inj |>.trans_eq dimW

theorem pencil_commonCentres_card_of_output {k : Type} [Field k] [Fintype k] {m : ℕ}
    (P : Pencil k m) (a : Vec k m) (ha : a∈P.commonRadical) (live : radicalOutput P a≠0)
    (keep : Vec k 2 → Prop) {σ : k} (nz : σ≠0) (v : Vec k m) :
    (commonCentres P keep σ v).card≤2*Fintype.card k := by
  classical
  let Q := radicalOutput P a
  let H := MvPolynomial.C σ*Q+MvPolynomial.C (dot v a)
  have hom := output_hom P a
  have origin : eval (0:Vec k 2) Q=0 := by simpa [Q] using hom.eval_smul (0:k) 0
  have point (t : Vec k 2) : eval t H=σ*eval t Q+dot v a := by simp [H]
  have nonzero : H≠0 := by
    intro gone
    have val := point 0
    rw [gone,map_zero,origin,mul_zero,zero_add] at val
    apply live
    change MvPolynomial.C σ*Q+MvPolynomial.C (dot v a)=0 at gone
    rw [←val,map_zero,add_zero] at gone
    exact (mul_eq_zero.mp gone).resolve_left (MvPolynomial.C_ne_zero.mpr nz)
  have degree : H.totalDegree≤2 := (totalDegree_add ..).trans (max_le (hom.C_mul σ).totalDegree_le (by simp))
  let Z := univ.filter fun t : Vec k 2 ↦ eval t H=0
  have sub : commonCentres P keep σ v⊆Z := fun t ht ↦ mem_filter.mpr
    ⟨mem_univ _,(point t).trans ((mem_filter.mp ht).2.2 a ha)⟩
  have bound := injectiveGrid_zeroCount (n:=1) (id : k → k) Function.injective_id rfl Fintype.card_pos H nonzero
  exact (card_le_card sub).trans ((by simpa [Z] using bound : Z.card≤H.totalDegree*Fintype.card k).trans
    (Nat.mul_le_mul_right _ degree))

/-- A uniform lower rank bound may replace equality of ranks on the chosen
centres. The number of possible ranks only changes the coefficient. -/
theorem pencil_variableRankCentre_norm {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {m r : ℕ}
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (P : Pencil k m) (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (mask keep : Vec k 2 → Prop) (rank : ∀ t,keep t → r≤(P.matrix t).rank) (D : ℝ) (nn : 0≤D)
    (cap : ∀ σ : k,σ≠0 → ∀ v : Vec k m,((commonCentres P keep σ v).card:ℝ)≤D) (h w : Vec k (m+2)) :
    ‖genericPart ψ F mask keep h w‖≤((m+1:ℕ):ℝ)*D*residueSize k^((m:ℝ)-r/2) := by
  let R (t : Vec k 2) : Fin (m+1) := ⟨(P.matrix t).rank,by
    have := (P.matrix t).rank_le_card_width.trans_eq (Fintype.card_fin m);omega⟩
  let U (i : Fin (m+1)) (t : Vec k 2) := keep t ∧ R t=i
  let G (i : Fin (m+1)) := genericPart ψ F mask (U i) h w
  have sum : genericPart ψ F mask keep h w=∑ i,G i := by
    unfold G genericPart scalarPiece phaseSum
    rw [←Finset.mul_sum]
    apply congrArg (_*·)
    rw [sum_comm (s:=univ (α:=Fin (m+1)))]
    apply sum_congr rfl;intro a _
    rw [sum_comm (s:=univ (α:=Fin (m+1)))]
    apply sum_congr rfl;intro b _
    rw [sum_comm (s:=univ (α:=Fin (m+1)))]
    apply sum_congr rfl;intro x _
    let t := back (m:=m) (n:=2) (x+(b/(a+b)) • h)
    dsimp only [Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single (R t) (fun i _ ne ↦ ?_) (by simp)]
    · simp only [U,show back (m:=m) (n:=2) (x+(b/(a+b)) • h)=t from rfl,eq_self,and_true]
    · simp only [U,show back (m:=m) (n:=2) (x+(b/(a+b)) • h)=t from rfl,Ne.symm ne,and_false,ite_false]
  have one : 1≤residueSize k := by
    change (1:ℝ)≤(Fintype.card k:ℝ)
    exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have term (i : Fin (m+1)) : ‖G i‖≤D*residueSize k^((m:ℝ)-r/2) := by
    by_cases any : ∃ t,U i t
    · obtain ⟨t,ht⟩ := any
      have ri : r≤ i.val := (rank t ht.1).trans_eq (congrArg Fin.val ht.2)
      have eq (t) (ht : U i t) : (P.matrix t).rank=i.val := congrArg Fin.val ht.2
      have bound := genericCentre_bound ψ nt odd hom P model mask (U i) eq D nn (fun σ nz v ↦
        (show ((commonCentres P (U i) σ v).card:ℝ)≤(commonCentres P keep σ v).card by
          exact_mod_cast card_le_card (show commonCentres P (U i) σ v⊆commonCentres P keep σ v from
            by
              intro t ht
              simp only [commonCentres,mem_filter,mem_univ,true_and] at ht ⊢
              exact ⟨ht.1.1,ht.2⟩)).trans (cap σ nz v)) h w
      exact bound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by
        have cmp : (r:ℝ)≤ i.val := by exact_mod_cast ri
        linarith)) nn)
    · have never : ∀ t,¬U i t := fun t ht ↦ any ⟨t,ht⟩
      have zero : G i=0 := by simp [G,genericPart,scalarPiece,phaseSum,never]
      rw [zero,norm_zero];exact mul_nonneg nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [sum]
  exact (norm_sum_le ..).trans ((sum_le_sum (fun i _ ↦ term i)).trans_eq (by simp [nsmul_eq_mul,mul_assoc]))

end DimensionGrowth
