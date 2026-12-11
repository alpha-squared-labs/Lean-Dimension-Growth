/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionCentre
import all DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionCentre
import Mathlib.Algebra.MvPolynomial.Funext

/-! Linear parameters of a projective variety over its algebraically closed
field chosen through an exterior point in the first affine chart. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
local notation "P" => Poly k (n+1)
local notation "piece" => Ideal (Poly k (n+1)) × ℕ × ℕ

private theorem pointForm (x : Vec k n) (I : Ideal (P)) (pr : IsProjectiveIdeal I)
    (out : Fin.cons 1 x ∉ zeroLocus k I) :
    ∃ (y : Vec k (n+1)) (F : P), y ∈ zeroLocus k I ∧ F.IsHomogeneous 1 ∧
      eval (Fin.cons 1 x) F=0 ∧ eval y F ≠ 0 := by
  obtain ⟨y,hy,ny⟩ := DimensionGrowth.projective_nonzero_vector pr
  have some_ : ∃ i : Fin n,y i.succ ≠ y 0 * x i := by
    by_contra! all
    have eq : y = y 0 • Fin.cons 1 x := by
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ j => simpa using all j
    have live : y 0 ≠ 0 := fun h ↦ ny (eq.trans (by rw [h,zero_smul]))
    have rat : (y 0)⁻¹ • y = Fin.cons 1 x := by
      conv_lhs => arg 2; rw [eq]
      rw [smul_smul,inv_mul_cancel₀ live,one_smul]
    exact out (rat ▸ homogeneous_zeroLocus_smul I pr.1 hy (y 0)⁻¹)
  obtain ⟨i,ne⟩ := some_
  let F : P := X i.succ - C (x i)*X 0
  refine ⟨y,F,hy,(isHomogeneous_X k i.succ).sub ((isHomogeneous_X k 0).C_mul _),by simp [F],?_⟩
  simpa only [F,map_sub,map_mul,eval_X,eval_C,sub_ne_zero,mul_comm] using ne

private theorem commonForm (x : Vec k n) (pieces : List (piece))
    (good : ∀ u ∈ pieces, IsProjectiveIdeal u.1 ∧ Fin.cons 1 x ∉ zeroLocus k u.1) :
    ∃ F : P, F.IsHomogeneous 1 ∧ eval (Fin.cons 1 x) F=0 ∧ ∀ u ∈ pieces, F ∉ u.1 := by
  classical
  choose y f on hom zero live using fun j : Fin pieces.length ↦ pointForm x (pieces.get j).1
    (good _ (pieces.get_mem j)).1 (good _ (pieces.get_mem j)).2
  let g (j : Fin pieces.length) : Poly k pieces.length := linForm (fun i ↦ eval (y j) (f i))
  have ng (j) : g j ≠ 0 := DimensionGrowth.linForm_nonzero (fun eq ↦ live j (congrFun eq j))
  have np : ∏ j, g j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ ng j
  obtain ⟨a,hit⟩ : ∃ a : Vec k pieces.length, eval a (∏ j, g j) ≠ 0 := by
    by_contra! all
    exact np (MvPolynomial.funext fun a ↦ (all a).trans (map_zero _).symm)
  rw [map_prod,Finset.prod_ne_zero_iff] at hit
  let F := ∑ i, C (a i) * f i
  refine ⟨F,IsHomogeneous.sum _ _ _ fun i _ ↦ (hom i).C_mul _,by simp only [F,map_sum,map_mul,zero,mul_zero,Finset.sum_const_zero],?_⟩
  rintro _ hu
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
  intro mem
  have h : eval (y j) F = 0 := on j F mem
  apply hit j (Finset.mem_univ j)
  simpa only [F,g,linForm,map_sum,map_mul,eval_X,eval_C,mul_comm] using h

omit [IsAlgClosed k] in
private theorem slice (x : Vec k n) (r : ℕ) (F : P) (hom : F.IsHomogeneous 1) (s : List (piece))
    (good : ∀ u ∈ s, IsProjectiveIdeal u.1 ∧ DimDegree u.1 u.2.1 u.2.2 ∧ u.2.1 < r+1 ∧
      Fin.cons 1 x ∉ zeroLocus k u.1 ∧ F ∉ u.1) :
    ∃ v : List (piece), (∀ u ∈ v, IsProjectiveIdeal u.1 ∧ DimDegree u.1 u.2.1 u.2.2 ∧
       u.2.1 < r ∧ Fin.cons 1 x ∉ zeroLocus k u.1) ∧ ∀ y : Vec k (n+1), y ≠ 0 →
       (∃ u ∈ s,y ∈ zeroLocus k u.1) → eval y F=0 → ∃ u ∈ v,y ∈ zeroLocus k u.1 := by
  induction s with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons u s ih =>
    obtain ⟨pr,deg,lt,out,live⟩ := good u List.mem_cons_self
    obtain ⟨l,_,h,cov⟩ := properSection_components u.1 pr deg hom live (by decide)
    obtain ⟨v,other,cover⟩ := ih fun t ht ↦ good t (List.mem_cons_of_mem _ ht)
    refine ⟨l++v,?_,?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with first|last
      · obtain ⟨minP,hp,d,_,dd⟩ := h t first
        exact ⟨hp,dd,by omega,fun yes ↦ out (zeroLocus_anti_mono (le_sup_left.trans minP.le) yes)⟩
      · exact other t last
    · rintro y ny ⟨t,ht,hy⟩ zero
      rcases List.mem_cons.mp ht with rfl|ht
      · obtain ⟨v,hv,yv⟩ := (cov y ny).mp ((mem_zeroLocus_principalSection _ _ _).mpr ⟨hy,zero⟩)
        exact ⟨v,List.mem_append_left _ hv,yv⟩
      · obtain ⟨v,hv,yv⟩ := cover y ny ⟨t,ht,hy⟩ zero
        exact ⟨v,List.mem_append_right _ hv,yv⟩

private theorem rows (x : Vec k n) (r : ℕ) (s : List (piece))
    (good : ∀ u ∈ s, IsProjectiveIdeal u.1 ∧ DimDegree u.1 u.2.1 u.2.2 ∧ u.2.1 < r ∧
      Fin.cons 1 x ∉ zeroLocus k u.1) :
    ∃ L : Fin r → P, (∀ i,(L i).IsHomogeneous 1 ∧ eval (Fin.cons 1 x) (L i)=0) ∧
      ∀ y : Vec k (n+1), (∃ u ∈ s,y ∈ zeroLocus k u.1) → (∀ i, eval y (L i)=0) → y=0 := by
  induction r generalizing s with
  | zero =>
    exact ⟨Fin.elim0,fun i ↦ i.elim0,fun _ ⟨u,h,_⟩ ↦ ((Nat.not_lt_zero _) (good u h).2.2.1).elim⟩
  | succ r ih =>
    obtain ⟨F,hom,zero,off⟩ := commonForm x s (fun u hu ↦ ⟨(good u hu).1,(good u hu).2.2.2⟩)
    obtain ⟨v,small,cover⟩ := slice x r F hom s (fun u hu ↦ ⟨(good u hu).1,(good u hu).2.1,(good u hu).2.2.1,
      (good u hu).2.2.2,off u hu⟩)
    obtain ⟨L,ok,centre⟩ := ih v small
    refine ⟨Fin.cons F L,Fin.cases ⟨hom,zero⟩ (fun i ↦ ok i),?_⟩
    intro y on all
    by_contra ne
    exact ne (centre y (cover y ne on (all 0)) (fun i ↦ all i.succ))

/-- A sequence of `d+1` hyperplanes through a given exterior point has no
common projective zero on the original variety, in every characteristic. -/
theorem exteriorPoint_linearParameters (x : Vec k n) (I : Ideal (P)) (pr : IsProjectiveIdeal I)
    {d δ : ℕ} (deg : DimDegree I d δ) (out : Fin.cons 1 x ∉ zeroLocus k I) :
    ∃ L : Fin (d+1) → P, (∀ i,(L i).IsHomogeneous 1 ∧ eval (Fin.cons 1 x) (L i)=0) ∧
      ∀ y ∈ zeroLocus k I, (∀ i,eval y (L i)=0) → y=0 := by
  obtain ⟨L,ok,rule⟩ := rows x (d+1) [(I,d,δ)] (by
    intro u hu; obtain rfl := List.mem_singleton.mp hu; exact ⟨pr,deg,Nat.lt_succ_self _,out⟩)
  exact ⟨L,ok,fun y hy ↦ rule y ⟨_,List.mem_singleton_self _,hy⟩⟩

end DimensionGrowth.Fourier
