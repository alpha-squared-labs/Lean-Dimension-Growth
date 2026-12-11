/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourCriticalGrid
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourOpenCharts
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalSingleCurveRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGroundPencil

/-! The critical original parameters with nonzero first normal displacement
satisfy the top row on a uniform codimension-seven support. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour
open Pencil
variable {k : Type} [Field k]

private def regroup : Vec k (9+9) →ₗ[k] Vec k (3+((6+6)+3)) :=
  LinearMap.funLeft k k (Fin.append (fun i : Fin 3 ↦ (i.natAdd 6).castAdd 9)
    (Fin.append (Fin.append (fun i : Fin 6 ↦ (i.castAdd 3).castAdd 9) (fun i : Fin 6 ↦ (i.castAdd 3).natAdd 9))
      (fun i : Fin 3 ↦ (i.natAdd 6).natAdd 9)))

private theorem regroup_apply (d v : Vec k 6) (p l : Vec k 3) :
    regroup (Fin.append (Fin.append d p) (Fin.append v l))=Fin.append p (Fin.append (Fin.append d v) l) := by
  funext i
  change (Fin.append (Fin.append d p) (Fin.append v l)) (Fin.append _ (Fin.append (Fin.append _ _) _) i)=_
  cases i using Fin.addCases with
  | left i => simp only [Fin.append_left,Fin.append_right]
  | right i =>
    cases i using Fin.addCases with
    | left i => cases i using Fin.addCases <;> simp only [Fin.append_right,Fin.append_left]
    | right i => simp only [Fin.append_left,Fin.append_right]

private theorem regroup_onto : Function.Surjective (regroup (k:=k)) := by
  intro z
  let p := front (n:=15) z;let t := back (m:=3) z
  let w := front (n:=3) t;let l := back (m:=12) t
  let d := front (n:=6) w;let v := back (m:=6) w
  refine ⟨Fin.append (Fin.append d p) (Fin.append v l),?_⟩
  rw [regroup_apply,show Fin.append d v=w from Fin.append_castAdd_natAdd,
    show Fin.append w l=t from Fin.append_castAdd_natAdd,show Fin.append p t=z from Fin.append_castAdd_natAdd]

theorem openCriticalSupport [NeZero (2:k)] [NeZero (3:k)] (F : Poly k 9) (hom : F.IsHomogeneous 3)
    (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4) (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (ess : quadricZeroCentreTangentEssential M B) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t) :
    ∃ S : Set (Vec (Alg k) (9+9)),complexity S 57 ∧ codimAtLeast S 7 ∧ ∀ z : Vec k (9+9),
      critical F M B (front z) (back z) → back (m:=6) (n:=3) (front (n:=9) z) 0≠0 → geomGrid S z := by
  let K := Alg k;let η := algebraMap k K;let A := M.map η
  let G (i : Fin 6) := geometric (B i)
  letI : NeZero (2:K) := ⟨by simpa only [←map_ofNat η 2] using (map_ne_zero η).mpr (NeZero.ne (2:k))⟩
  obtain ⟨P,ph,ev⟩ := dualQuadric A (sym.map η)
  let V := (quadricRadicalOutputMap M B).range
  have dim := quadricRadicalOutput_finrank M B ess
  obtain ⟨f,⟨r,rep⟩,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show V≠⊥ from fun eq ↦ by change finrank k V+M.rank=6 at dim;rw [eq,finrank_bot,rk] at dim;omega)
  have qn : geometric f≠0 := (map_ne_zero_iff _ (map_injective _ η.injective)).mpr nz
  have rank : A.rank=4 := (RegularRadical.matrixRank_map M η).trans rk
  obtain ⟨Z,cx,dimZ,hit⟩ := openChart A (sym.map η) rank G (fun i ↦ (bh i).map η) P ph ev (geometric f)
    ((quadricRadicalOutput_homogeneous M B bh f ⟨r,rep⟩).map η) qn
  have cd : codimAtLeast Z 7 := Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=11) dimZ⟩
  refine ⟨regroup ⁻¹' Z,complexity_linearPullback regroup cx,codimAtLeast_surjectivePreimage regroup regroup_onto cd,?_⟩
  intro z crit first
  let h := front (n:=9) z;let w := back (m:=9) z
  let p := back (m:=6) (n:=3) h;let d := front (m:=6) (n:=3) h
  let v := front (m:=6) (n:=3) w;let l := back (m:=6) (n:=3) w
  have extApp {m n : ℕ} (x : Vec k m) (y : Vec k n) : extendVec η (Fin.append x y)=Fin.append (extendVec η x) (extendVec η y) := by
    funext i;cases i using Fin.addCases <;> simp only [extendVec,Fin.append_left,Fin.append_right]
  change regroup (extendVec η z)∈Z
  rw [←show Fin.append h w=z from Fin.append_castAdd_natAdd,←show Fin.append d p=h from Fin.append_castAdd_natAdd,
    ←show Fin.append v l=w from Fin.append_castAdd_natAdd,extApp,extApp,extApp,regroup_apply,hit]
  have root : eval p f=0 := rep ▸ (crit.1 r).2
  refine ⟨(map_ne_zero η).mpr first,((MvPolynomial.map_eval η p f).symm).trans (by rw [root,map_zero]),?_⟩
  exact criticalGrid η hom M sym B bh c ch model h w crit P ev

theorem openCriticalRows [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (odd : ringChar k≠2)
    (F : Poly k 9) (hom : F.IsHomogeneous 3) (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t)
    (ψ : AddChar k ℂ) (nt : ψ≠1) : fitsFifth (fun z : Vec k (9+9) ↦
      if critical F M B (front z) (back z) ∧ back (m:=6) (n:=3) (front (n:=9) z) 0≠0 then
        scalarPlaneAverage (quadricPhysicalPair F ψ (front z) (back z)) else 0) 2 (18+Fintype.card Bool*(18+max 19 57)+Fintype.card Bool) := by
  obtain ⟨S,cx,cd,on⟩ := openCriticalSupport F hom M sym rk B bh ess c ch model
  apply MovingRadical.supportedFifthRows 7 57 7 (by decide) 6 2 (by norm_num) (by norm_num) (by decide) S cx cd _
  · intro z
    split_ifs
    swap
    · rw [norm_zero];exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    let T := quadricPhysicalPair F ψ (front (n:=9) z) (back (m:=9) z)
    let q := residueSize k
    have bd : ∑ s,‖T s‖ ≤ (Fintype.card (Vec k 2):ℝ)*(2*q^6) := by
      simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun s _ ↦ coarse_pair F M sym rk B bh ess _ model ψ nt odd (front z) (back z) s)
    have card : (Fintype.card (Vec k 2):ℝ)=q^2 := by simp [Vec,q,residueSize,Fintype.card_fun]
    rw [card] at bd
    have pos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
    rw [scalarPlaneAverage,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    change q⁻¹^2*‖∑ s,T s‖≤2*q^(6:ℝ)
    rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans bd) (sq_nonneg _)).trans_eq (by field_simp)
  · intro z nz
    by_contra miss
    have off : ¬(critical F M B (front z) (back z) ∧ back (m:=6) (n:=3) (front (n:=9) z) 0≠0) := fun pf ↦ miss (on z pf.1 pf.2)
    exact nz (ite_eq_right off)

end DimensionGrowth.NineRankFour
