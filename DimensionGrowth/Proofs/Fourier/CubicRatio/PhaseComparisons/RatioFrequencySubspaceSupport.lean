/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioShiftInverseGraph
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseZeroFrequencies
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Original frequencies parametrized simultaneously over a restricted
displacement space and a fixed ternary ratio stratum. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

set_option maxHeartbeats 600000 in
theorem ratioFrequencySubspaceCoordinates (n m b a : ℕ) (e : Fin a → Fin ((n+n)+1)) :
    ∃ B : ℕ,∀ (k : Type) [Field k] (F : Poly k n) (Y : Dual k (Vec k n))
      (Z : Vec k n →ₗ[k] Vec k m) (D : Submodule k (Vec k n)) (t : k) (r : ℕ) (S : Set (Vec (Alg k) (m+1))),
      F.IsHomogeneous 3 → r+finrank k D+1≤a → complexity S b → dimAtMost S r →
      ∃ A : Set (Vec (Alg k) a),complexity A B ∧ codimAtLeast A (a-(r+finrank k D+1)) ∧
      ∀ (h w : Vec k n) (l : Vec k m) (κ s : k),h∈D → Y h≠0 →
        geomGrid S (Fin.snoc l κ) →
        (∀ x, dot w x = -(t*s^3)*dot (gradientAt F h) x+
          ((κ+(t*s^3)*eval h F-s*dot l (Z h))/(Y h))*Y x+s*dot l (Z x)) →
        geomGrid A ((Fin.append (Fin.append h w) (fun _ : Fin 1 ↦ t*s^3)) ∘ e) := by
  obtain ⟨c,graph⟩ := ratioShiftInverseGraph n
  obtain ⟨B,img⟩ := ratioRestrictedShiftImageTo n m b c a
  refine ⟨B,?_⟩
  intro k _ F Y Z D t r S hom cap cx dim
  obtain ⟨V,vc,vd,graphHit⟩ := graph k D Y
  let N := ((n+1)+(m+1))+1
  let ix (i : Fin n) : Fin N := (i.castSucc.castAdd (m+1)).castAdd 1
  let it (i : Fin (m+1)) : Fin N := (i.natAdd (n+1)).castAdd 1
  let L (i : Fin m) : Poly k N := X (it i.castSucc)
  let q : Poly k N := X (((Fin.last n).castAdd (m+1)).castAdd 1)
  let u : Poly k N := X (Fin.last ((n+1)+(m+1)))
  let U := C t*u^3
  let Pz (i : Fin m) := functionalPolynomial ((LinearMap.proj i).comp Z)
  let pair := ∑ i,L i*rename ix (Pz i)
  let eta := q*(X (it (Fin.last m))+U*rename ix F-u*pair)
  let Fr (i : Fin n) := -U*rename ix (pderiv i F)+eta*C (Y (Pi.single i 1))+
    u*∑ j,L j*C (Z (Pi.single i 1) j)
  let out := Fin.append (fun i ↦ X (ix i)) Fr
  have du : u.totalDegree≤1 := (totalDegree_X ..).le
  have dU : U.totalDegree≤3 := (totalDegree_mul ..).trans (by
    have h := totalDegree_pow u 3
    simp only [totalDegree_C,zero_add];omega)
  have dl (i) : (L i).totalDegree≤1 := (totalDegree_X ..).le
  have dp : pair.totalDegree≤2 := totalDegree_finsetSum_le fun j _ ↦
    (totalDegree_mul ..).trans (Nat.add_le_add (dl j) ((totalDegree_rename_le ..).trans (functionalPolynomial_hom _).totalDegree_le))
  have de : eta.totalDegree≤7 := (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X ..).le
    ((totalDegree_sub ..).trans (max_le ((totalDegree_add ..).trans (max_le ((totalDegree_X ..).le.trans (by decide))
      ((totalDegree_mul ..).trans (Nat.add_le_add dU ((totalDegree_rename_le ..).trans hom.totalDegree_le)))))
      (((totalDegree_mul ..).trans (Nat.add_le_add du dp)).trans (by decide)))))
  have dego (i) : (out i).totalDegree≤8 := by
    cases i using Fin.addCases with
    | left j => rw [show out (j.castAdd n)=X (ix j) from Fin.append_left ..];exact (totalDegree_X ..).le.trans (by decide)
    | right j =>
      rw [show out (j.natAdd n)=Fr j from Fin.append_right ..]
      apply (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans (max_le ?_ ?_)) ?_)
      · have d1 := totalDegree_mul (-U) (rename ix (pderiv j F))
        rw [totalDegree_neg] at d1
        exact (d1.trans (Nat.add_le_add dU ((totalDegree_rename_le ..).trans (show (pderiv j F).IsHomogeneous 2 from hom.pderiv).totalDegree_le))).trans (by decide)
      · exact ((totalDegree_mul ..).trans (by simpa using de : eta.totalDegree+(C (Y (Pi.single j 1)) : Poly k N).totalDegree≤7)).trans (by decide)
      · have sm : (∑ a,L a*C (Z (Pi.single j 1) a)).totalDegree≤1 := totalDegree_finsetSum_le fun a _ ↦
          (totalDegree_mul ..).trans (by simpa using dl a)
        exact ((totalDegree_mul ..).trans (Nat.add_le_add du sm)).trans (by decide)
  let allOut := Fin.append out (fun _ : Fin 1 ↦ U)
  have dAll (j) : (allOut j).totalDegree≤8 := by
    cases j using Fin.addCases with
    | left i => simpa only [allOut,Fin.append_left] using dego i
    | right i => simpa only [allOut,Fin.append_right] using dU.trans (by decide : 3≤8)
  let ι := algebraMap k (Alg k)
  have degree {v : ℕ} (Q : Poly k v) : (geometric Q).totalDegree=Q.totalDegree := by
    change (map ι Q).totalDegree=Q.totalDegree
    unfold totalDegree;rw [support_map_of_injective _ ι.injective]
  obtain ⟨A,ac,ad,into⟩ := img (Alg k) r (finrank k D) cap S cx dim V vc vd
    (fun i ↦ geometric (allOut (e i))) (fun i ↦ (degree _).le.trans (dAll (e i)))
  refine ⟨A,ac,ad,?_⟩
  intro h w l κ s hd live on reconstruct
  let hq : Vec k (n+1) := Fin.snoc h (Y h)⁻¹
  let freq : Vec k (m+1) := Fin.snoc l κ
  let arg : Vec k N := Fin.append (Fin.append hq freq) ![s]
  have atH (i) : arg (ix i)=h i := by simp [arg,ix,hq,Fin.append_left,Fin.snoc_castSucc]
  have atL (i) : arg (it i)=freq i := by simp [arg,it,Fin.append_left,Fin.append_right]
  have atS : eval arg u=s := by
    rw [show u=X ((0:Fin 1).natAdd ((n+1)+(m+1))) from rfl,eval_X]
    exact Fin.append_right (Fin.append hq freq) ![s] 0
  have atU : eval arg U=t*s^3 := by simp only [U,map_mul,map_pow,eval_C,atS]
  have atq : eval arg q=(Y h)⁻¹ := by simp only [q,eval_X,arg,Fin.append_left,hq,Fin.snoc_last]
  have atP (Q : Poly k n) : eval arg (rename ix Q)=eval h Q := by
    rw [eval_rename,show arg ∘ ix=h from funext atH]
  have atPair : eval arg pair=dot l (Z h) := by
    simp only [pair,map_sum,map_mul,L,eval_X,atL,atP,Pz,eval_functionalPolynomial]
    simp [freq,dot]
  have atEta : eval arg eta=(Y h)⁻¹*(κ+(t*s^3)*eval h F-s*dot l (Z h)) := by
    simp only [eta,map_mul,map_sub,map_add,eval_X,atL,atU,atP,atS,atPair,atq,freq,Fin.snoc_last]
  have matchOut (i) : eval arg (out i)=(Fin.append h w) i := by
    cases i using Fin.addCases with
    | left j => simp only [out,Fin.append_left,eval_X,atH]
    | right j =>
      rw [show out (j.natAdd n)=Fr j from Fin.append_right ..,Fin.append_right]
      have rel := reconstruct (Pi.single j 1)
      simp only [show ∀ v : Vec k n,dot v (Pi.single j 1)=v j from fun v ↦ dotProduct_single_one ..] at rel
      rw [rel]
      simp only [Fr,map_add,map_neg,map_mul,map_sum,L,eval_X,atL,atP,atU,atEta,atS,eval_C,freq,Fin.snoc_castSucc]
      change _=-(t*s^3)*eval h (pderiv j F)+_+_
      simp only [dot,div_eq_mul_inv];ring
  have matchAll (i) : eval arg (allOut i)=(Fin.append (Fin.append h w) (fun _ : Fin 1 ↦ t*s^3)) i := by
    cases i using Fin.addCases with
    | left j => simpa only [allOut,Fin.append_left] using matchOut j
    | right j => simpa only [allOut,Fin.append_right] using atU
  have lift {v : ℕ} (x : Vec k v) (Q : Poly k v) :
      eval (extendVec ι x) (geometric Q)=ι (eval x Q) := (MvPolynomial.map_eval ι x Q).symm
  have inside : extendVec ι hq∈V := graphHit h hd live
  have ans := into (extendVec ι hq) (extendVec ι freq) (extendVec ι ![s]) inside on
  have packed {v w : ℕ} (a : Vec k v) (z : Vec k w) : Fin.append (extendVec ι a) (extendVec ι z)=extendVec ι (Fin.append a z) := by
    funext i;cases i using Fin.addCases <;> simp [extendVec]
  rw [packed,packed] at ans
  change (fun i ↦ eval (extendVec ι arg) (geometric (allOut (e i))))∈A at ans
  change (fun i ↦ ι ((Fin.append (Fin.append h w) (fun _ : Fin 1 ↦ t*s^3)) (e i)))∈A
  simpa only [lift,matchAll] using ans

theorem ratioFrequencySubspaceSupport (n m b : ℕ) :
    ∃ B : ℕ,∀ (k : Type) [Field k] (F : Poly k n) (Y : Dual k (Vec k n))
      (Z : Vec k n →ₗ[k] Vec k m) (D : Submodule k (Vec k n)) (t : k) (r : ℕ) (S : Set (Vec (Alg k) (m+1))),
      F.IsHomogeneous 3 → r+finrank k D+1≤n+n → complexity S b → dimAtMost S r →
      ∃ A : Set (Vec (Alg k) (n+n)),complexity A B ∧ codimAtLeast A ((n+n)-(r+finrank k D+1)) ∧
      ∀ (h w : Vec k n) (l : Vec k m) (κ s : k),h∈D → Y h≠0 →
        geomGrid S (Fin.snoc l κ) →
        (∀ x, dot w x = -(t*s^3)*dot (gradientAt F h) x+
          ((κ+(t*s^3)*eval h F-s*dot l (Z h))/(Y h))*Y x+s*dot l (Z x)) →
        geomGrid A (Fin.append h w) := by
  obtain ⟨B,support⟩ := ratioFrequencySubspaceCoordinates n m b (n+n) (Fin.castAdd 1)
  refine ⟨B,?_⟩
  intro k _ F Y Z D t r S hom cap cx dim
  obtain ⟨A,ac,ad,hit⟩ := support k F Y Z D t r S hom cap cx dim
  refine ⟨A,ac,ad,?_⟩
  intro h w l κ s hd live on reconstruct
  simpa only [Function.comp_def,Fin.append_left] using hit h w l κ s hd live on reconstruct

end DimensionGrowth
