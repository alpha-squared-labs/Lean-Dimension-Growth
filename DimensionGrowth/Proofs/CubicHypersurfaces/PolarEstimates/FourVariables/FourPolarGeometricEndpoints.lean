/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarAffineSlices
import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.ShiftedSmoothCubicSums
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarGoodIntegerGraphs

/-! The two cubic endpoint identities on a slice remain polynomial identities
over the algebraic closure, even when the original field is finite. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem fourPolar_geometricFreeze {k : Type} [Field k] {m s : ℕ} (F : Poly k (m+s))
    (z : Vec k s) (x : Vec (Alg k) m) :
    eval x (geometric (freezeTrailing z F))=eval (Fin.append x (algebraMap k (Alg k) ∘ z)) (geometric F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [geometric,freezeTrailing]
  | add f g hf hg => simpa only [map_add,geometric] using congrArg₂ (·+·) hf hg
  | mul_X f i hf =>
    simp only [map_mul,geometric,map_X,eval_X]
    rw [show eval x (map _ ((freezeTrailing z) f))=_ from hf]
    congr 1
    cases i using Fin.addCases with
    | left j => simp [freezeTrailing]
    | right j => simp [freezeTrailing,-Fin.natAdd_eq_addNat]

/-- In residue characteristic greater than three, agreement on every rational
point detects polynomials of degree at most three in any number of coordinates. -/
theorem fourPolar_geometricEndpoints {k : Type} [Field k] {m s : ℕ} (large : 3<ringChar k)
    (F : Poly k (m+s)) (hom : F.IsHomogeneous 3) (h : Vec k (m+s)) (z : Vec k s)
    (q f : Poly k m) (dq : q.totalDegree=2) (df : f.totalDegree=3)
    (nonzero : freezeTrailing (0:Vec k s) F≠0)
    (original : ∀ x : Vec k m,eval x f=eval (Fin.append x z) F ∧ eval x (f+q)=eval (Fin.append x z+h) F)
    (x : Vec (Alg k) m) :
    eval x (geometric f)=eval (Fin.append x (algebraMap k (Alg k) ∘ z)) (geometric F) ∧
      eval x (geometric (f+q))=eval (Fin.append x (algebraMap k (Alg k) ∘ z)+algebraMap k (Alg k) ∘ h) (geometric F) := by
  let ι := algebraMap k (Alg k)
  have ext (P Q : Poly k m) (dp : P.totalDegree≤3) (dQ : Q.totalDegree≤3)
      (values : ∀ x,eval x P=eval x Q) : P=Q := by
    apply sub_eq_zero.mp
    by_contra nz
    obtain ⟨v,hit⟩ := positiveChar_boundedPolynomialValue (P-Q) nz ((totalDegree_sub ..).trans (max_le dp dQ)) large
    exact hit (by rw [map_sub,values,sub_self])
  have eq := ext f (freezeTrailing z F) df.le (cubicSlice_leading F hom z).1
    (fun y ↦ (original y).1.trans (eval_freezeTrailing ..).symm)
  let d : Vec k m := front h
  let p : Vec k s := back h
  let G := freezeTrailing (z+p) F
  have gdeg := (cubicSlice_atInfinity F hom nonzero (z+p)).1
  have add {K : Type} [Field K] (a : Vec K m) (b : Vec K s) (u : Vec K (m+s)) :
      Fin.append (a+front u) (b+back u)=Fin.append a b+u := by
    funext i
    cases i using Fin.addCases <;> simp [front,back,-Fin.natAdd_eq_addNat]
  have eq' := ext (f+q) (affineTranslate d G) ((totalDegree_add ..).trans (max_le df.le (dq.le.trans (by decide))))
    (affineTranslate_cubic_leading d G gdeg).1.le (fun y ↦ by
      rw [(original y).2,affineTranslate_eval,show G=freezeTrailing _ F from rfl,eval_freezeTrailing]
      congr 2
      simpa only [d,p,add_comm d y] using (add y z h).symm)
  refine ⟨eq ▸ fourPolar_geometricFreeze F z x,?_⟩
  rw [eq',geometric,affineTranslate_map,affineTranslate_eval]
  change eval _ (geometric (freezeTrailing (z+p) F))=_
  rw [fourPolar_geometricFreeze]
  congr 2
  have tail : ι ∘ (z+p)=ι ∘ z+back (m:=m) (ι ∘ h) := funext fun i ↦ ι.map_add _ _
  change Fin.append (_+_) (ι ∘ (z+p))=Fin.append x (ι ∘ z)+ι ∘ h
  rw [tail]
  exact (add x (ι ∘ z) (ι ∘ h))

end DimensionGrowth
