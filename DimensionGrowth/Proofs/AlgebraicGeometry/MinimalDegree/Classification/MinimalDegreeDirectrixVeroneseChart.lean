/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeDirectrixProjection
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollVeroneseParameterMaps

/-! An inner projection with transverse exceptional plane on the cubic
scroll recovers the original affine Veronese parametrization in the
given coordinates. All the degree-zero coordinates remain free. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.ScrollBlocks

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n v d c : ℕ}

/-- On a nonempty principal open of the original cone the inverse is an
actual linear image of the Veronese map. Every parameter point, including
the boundary of this chart, belongs to the original cone. -/
theorem directrix_veronese_chart {S : Set (Vec k (n+1))} (cl : closedCone S)
    (pr : (vanishingIdeal k S).IsPrime) (sp : Submodule.span k S=⊤) (deg : coneDegree S d (c+2))
    (size : d+c+1=n) (p : Vec k (n+1)) (on : p∈S) (nv : ∃ x∈S,∃ t : k,x+t • p∉S)
    (T : Vec k (n+1) →ₗ[k] Vec k n) (onto : Function.Surjective T) (ker : T.ker=k ∙ p)
    (E : Vec k n ≃ₗ[k] (Vec k v × Vec k 5))
    (present : ∀ z A B C, E.symm (z,![A*B,A*C,B^2,B*C,C^2])∈zeroLocus k (vanishingIdeal k (T '' S)))
    (chart : ∀ y∈zeroLocus k (vanishingIdeal k (T '' S)), (E y).2 2≠0 →
      ∃ A B C, (E y).2=![A*B,A*C,B^2,B*C,C^2])
    (exceptional : ∀ y∈(curveConeTangent (vanishingIdeal k S) p).map T, (E y).2 2=0 ∧ (E y).2 4=0) :
    ∃ J : (Vec k v × Vec k 6) →ₗ[k] Vec k (n+1),
      (∀ z A B C,J (z,veroneseProducts A B C)∈S) ∧
      (∀ x∈S,(E (T x)).2 2≠0 → ∃ z A B C,J (z,veroneseProducts A B C)=x) := by
  classical
  let W := (curveConeTangent (vanishingIdeal k S) p).map T
  let tail : Vec k 6 →ₗ[k] Vec k 5 := LinearMap.pi fun i ↦ LinearMap.proj i.succ
  let B := E.symm.toLinearMap.comp ((LinearMap.fst k (Vec k v) (Vec k 6)).prod (tail.comp (LinearMap.snd k _ _)))
  have model (z : Vec k v) (a b t : k) :
      B (z,veroneseProducts a b t)=E.symm (z,![a*b,a*t,b^2,b*t,t^2]) := rfl
  obtain ⟨R,inv⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (y) : T (R y)=y := DFunLike.congr_fun inv y
  let N := innerProjectionNormal S p R
  have range : N.range=W.dualAnnihilator := minimalDegree_innerProjection_normalRange cl pr sp deg size p on nv T R split ker
  have get (h : Fin 5) (hz : ∀ y∈W, (E y).2 h=0) : ∃ q : coneQuadrics S, ∀ y, N q y=(E y).2 h := by
    let F := (LinearMap.proj h).comp ((LinearMap.snd k (Vec k v) (Vec k 5)).comp E.toLinearMap)
    have mem : F∈W.dualAnnihilator := (Submodule.mem_dualAnnihilator _).mpr hz
    obtain ⟨q,eq⟩ := range.symm ▸ mem
    exact ⟨q,DFunLike.congr_fun eq⟩
  obtain ⟨first,hf⟩ := get 2 (fun y hy ↦ (exceptional y hy).1)
  obtain ⟨last,hl⟩ := get 4 (fun y hy ↦ (exceptional y hy).2)
  let Q (q : coneQuadrics S) := linearPullback R q.val
  let P (q : coneQuadrics S) := aeval (veroneseParamMap B) (Q q)
  have weighted : (P first).IsWeightedHomogeneous veroneseWeight 4 :=
    weighted_substitution veroneseWeight _ (homogeneous_linearPullback R first.property.1) _ (veroneseParamMap_weighted B)
  have cross : P first*(X (.inr 2))^2=P last*(X (.inr 1))^2 := by
    apply veroneseParam_ext
    intro z a b t
    have inZ := present z a b t
    have rel := innerProjectionNormal_cross p on T R split ker first last inZ
    change eval _ (Q first)*N last _=eval _ (Q last)*N first _ at rel
    rw [hl,hf,E.apply_symm_apply] at rel
    change eval _ (Q first)*t^2=eval _ (Q last)*b^2 at rel
    simp only [P,map_mul,map_pow,eval_X,eval_veroneseParamMap,model]
    exact rel
  obtain ⟨f,factor⟩ := squareCross_linear weighted cross
  let J := (R.comp B)-f.smulRight p
  have recover (x : Vec k (n+1)) (hx : x∈S) (z : Vec k v) (a b t : k)
      (tx : T x=B (z,veroneseProducts a b t)) (nz : b≠0) : J (z,veroneseProducts a b t)=x := by
    let h := (z,veroneseProducts a b t)
    have target : T x=B h := tx
    have diff : x-R (B h)∈T.ker := by rw [LinearMap.mem_ker,map_sub,split,target,sub_self]
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (ker ▸ diff)
    have back : R (B h)+s • p=x := by rw [hs]; abel
    have root := innerProjectionNormal_graph p on R first (B h) s
    rw [back,show eval x first.val=0 from first.property.2 x hx] at root
    change 0=eval (B h) (Q first)+s*N first (B h) at root
    have num : eval (B h) (Q first)=b^2*f h :=
      (eval_veroneseParamMap B (Q first) z a b t).symm.trans (factor z a b t)
    have den : N first (B h)=b^2 := by rw [hf,model,E.apply_symm_apply]; rfl
    rw [num,den] at root
    have scale : -f h=s := by
      apply (mul_right_inj' (pow_ne_zero 2 nz)).mp
      linear_combination root
    change R (B h)-f h • p=x
    rw [sub_eq_add_neg,←neg_smul,scale,back]
  have onChart (z : Vec k v) (a b t : k) (nz : b≠0) : J (z,veroneseProducts a b t)∈S := by
    have inZ := present z a b t
    have off : E.symm (z,![a*b,a*t,b^2,b*t,t^2])∉W := by
      intro hw
      have h := (exceptional _ hw).1
      rw [E.apply_symm_apply] at h
      exact (pow_ne_zero 2 nz) h
    obtain ⟨x,⟨hx,tx⟩,_⟩ := (minimalDegree_innerProjection_fibre_at cl pr sp deg size p on nv T onto ker _ inZ).1 off
    exact (recover x hx z a b t (tx.trans (model z a b t).symm) nz).symm ▸ hx
  refine ⟨J,?_,?_⟩
  · intro z a b t
    rw [←cl.1]
    intro q hq
    exact veroneseParam_vanishing J q (fun w A B' C' hb ↦ hq _ (onChart w A B' C' hb)) z a b t
  · intro x hx nz
    obtain ⟨a,b,t,repr⟩ := chart (T x) (zeroLocus_vanishingIdeal_le _ ⟨x,hx,rfl⟩) nz
    have nb : b≠0 := by intro e; rw [repr,e] at nz; simp at nz
    let z := (E (T x)).1
    have eq : T x=B (z,veroneseProducts a b t) := E.injective (by rw [model,E.apply_symm_apply]; exact Prod.ext rfl repr)
    exact ⟨z,a,b,t,recover x hx z a b t eq nb⟩

end DimensionGrowth.ScrollBlocks
