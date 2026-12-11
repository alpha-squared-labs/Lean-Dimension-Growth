/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarFibres
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreSupports
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A compatible nonzero scalar puts the original frequency in an explicit
polynomial image. All choices of a basis are over the residue field. -/
@[expose] public noncomputable section
open MvPolynomial Module Finset
open scoped Classical
namespace DimensionGrowth.Pencil

/-- If the translated tangent frequency belongs to a d-dimensional subspace,
its support in the joint original parameter space has codimension m-d-1.
The bounds are chosen before the field, cubic and subspace. -/
theorem rayFrequencySupport (m d : ℕ) (size : d+1≤m) :
    ∃ B : ℕ, ∀ (k : Type) [Field k] (F : Poly k (m+2)) (_hom : F.IsHomogeneous 3)
      (W : Submodule k (Vec k m)), finrank k W=d →
      ∃ S : Set (Vec (Alg k) ((m+2)+(m+2))), complexity S B ∧ codimAtLeast S (m-(d+1)) ∧
        ∀ (h w : Vec k (m+2)) (u : k), front (n:=2) w+u • front (n:=2) (gradientAt F h) ∈ W →
        geomGrid S (Fin.append h w) := by
  let a := ((m+2)+2)+d
  obtain ⟨B,images⟩ := ZeroCentre.polynomialImages a ((m+2)+(m+2)) 3 (by dsimp [a]; omega) (by decide)
  refine ⟨B,?_⟩
  intro k _ F hom W wd
  let basis := finBasisOfFinrankEq k W wd
  let hi (i : Fin (m+2)) := ((i.castAdd 2).castAdd d).castAdd 1
  let li (i : Fin 2) := ((i.natAdd (m+2)).castAdd d).castAdd 1
  let vi (j : Fin d) := (j.natAdd ((m+2)+2)).castAdd 1
  let ui := (0:Fin 1).natAdd a
  let V (i : Fin m) : Poly k (a+1) := ∑ j,MvPolynomial.C ((basis j).val i)*X (vi j)
  let v (i : Fin m) : Poly k (a+1) := V i-X ui * rename hi (pderiv (i.castAdd 2) F)
  let w := Fin.append v (fun i ↦ X (li i))
  let out := Fin.append (fun i ↦ X (hi i)) w
  have dV (i) : (V i).totalDegree≤1 := (totalDegree_finsetSum ..).trans (Finset.sup_le fun j _ ↦
    (isHomogeneous_C_mul_X _ _).totalDegree_le)
  have dv (i) : (v i).totalDegree≤3 := by
    apply (totalDegree_sub ..).trans (max_le ((dV i).trans (by decide)) ?_)
    exact (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X _).le
      ((totalDegree_rename_le ..).trans (show (pderiv (i.castAdd 2) F).IsHomogeneous 2 from hom.pderiv).totalDegree_le))
  have dw (i : Fin (m+2)) : (w i).totalDegree≤3 := by
    cases i using Fin.addCases (m:=m) (n:=2) with
    | left i => simpa [w] using dv i
    | right i => simp [w,-Fin.natAdd_eq_addNat]
  have dout (i : Fin ((m+2)+(m+2))) : (out i).totalDegree≤3 := by
    cases i using Fin.addCases (m:=m+2) (n:=m+2) with
    | left i => simp [out]
    | right i => simpa [out,-Fin.natAdd_eq_addNat] using dw i
  obtain ⟨S,_,cs,ds,_,_,record⟩ := images k 1 out one_ne_zero (by simp) dout
  refine ⟨S,cs,by simpa only [show ((m+2)+(m+2))-(a+1)=m-(d+1) by dsimp [a]; omega] using ds,?_⟩
  intro h f u compatible
  let x : W := ⟨_,compatible⟩
  let c := basis.equivFun x
  let y : Vec k (a+1) := Fin.append (Fin.append (Fin.append h (back (m:=m) (n:=2) f)) c) (fun _ ↦ u)
  have yh : y ∘ hi=h := by funext i; simp [y,hi]
  have yl (i) : y (li i)=back (m:=m) (n:=2) f i := by simp [y,li,-Fin.natAdd_eq_addNat]
  have yc (j) : y (vi j)=c j := by simp [y,vi,-Fin.natAdd_eq_addNat]
  have yu : y ui=u := Fin.append_right .. 
  have val (i : Fin m) : eval y (v i)=front (n:=2) f i := by
    have coords := congrArg (fun z : W ↦ z.val i) (basis.sum_equivFun x)
    have eq : ∑ j,(basis j).val i*c j=x.val i := by
      simpa only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c,mul_comm] using coords
    simp only [v,V,map_sub,map_mul,map_sum,eval_X,eval_C,eval_rename,yh,yc,yu,eq]
    exact add_sub_cancel_right _ _
  have vw (i) : eval y (w i)=f i := by
    cases i using Fin.addCases (m:=m) (n:=2) with
    | left i => simpa [w,front] using val i
    | right j => simpa [w,back,-Fin.natAdd_eq_addNat] using yl j
  have result : (fun i ↦ eval y (out i))=Fin.append h f := by
    funext i
    cases i using Fin.addCases (m:=m+2) (n:=m+2) with
    | left i => simpa [out] using congrFun yh i
    | right j => simpa [out,-Fin.natAdd_eq_addNat] using vw j
  exact result ▸ (record y).1

end DimensionGrowth.Pencil
