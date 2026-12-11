/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeRank
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests

/-! The first displacement conditions in the opposite-scalar rank loci.
Rank at most four cuts a proper hypersurface, and rank at most two
forces both normal coordinates and the scalar shift to vanish. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth.MovingEightOpposite
variable {k : Type} [Field k]

private theorem entry_rank {n m : ℕ} (A : Matrix (Fin n) (Fin m) k) {i j} (nz : A i j ≠ 0) : 1≤A.rank := by
  let e {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n := ⟨fun _ ↦ i,fun _ _ _ ↦ Subsingleton.elim ..⟩
  exact (flagFrame_rank_iff_minor A 1).mpr ⟨e i,e j,by rw [Matrix.det_fin_one]; exact nz⟩

private theorem pencil_rank {P : Pencil k 2} (all : ∀ p : Vec k 2,p≠0 → P.matrix p≠0)
    {p : Vec k 2} (np : p≠0) : 1≤(P.matrix p).rank := by
  obtain ⟨i,nz⟩ := Function.ne_iff.mp (all p np)
  obtain ⟨j,cell⟩ := Function.ne_iff.mp nz
  exact entry_rank _ cell

private theorem jac_rank (b : Fin 2 → Poly k 2) (H : Poly k 2) {p : Vec k 2} (np : p≠0) (w : k) :
    1≤(movingEightOutputJacobian b H p w).rank := by
  obtain ⟨i,live⟩ := Function.ne_iff.mp np
  change p i ≠ 0 at live
  fin_cases i
  · exact entry_rank _ (i:=(0:Fin 3)) (j:=2) live
  · exact entry_rank _ (i:=(1:Fin 3)) (j:=2) live

private theorem minor_two {n m : ℕ} (A : Matrix (Fin n) (Fin m) k) (r : Fin 2 → Fin n) (c : Fin 2 → Fin m)
    (nz : (A.submatrix r c).det≠0) : 2≤A.rank := by
  have cap := rank_submatrix_le A r c
  simpa [rank_of_det_ne_zero nz] using cap

variable [Infinite k] [NeZero (2:k)]

/-- All shifts with nonzero normal part have polar rank at least three. -/
theorem rank_at_nonzero_normal {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2)
    (all : ∀ p : Vec k 2,p≠0 → P.matrix p≠0) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (model : ∀ a y, eval (Fin.append a y) F = dot a (MovingEightPair.output b H y)+MovingEightPair.remainder P y)
    (h : Vec k 8) (np : (![h 3,h 4] : Vec k 2)≠0) : 3≤(hessian F h).rank := by
  have cap := shift_rank hom P b H model h
  have first := jac_rank b H np (h 5)
  have second := pencil_rank all np
  omega

/-- At zero normal displacement a nonzero scalar shift gives two
independent coefficient-normal pairings. -/
theorem rank_two_support {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2)
    (all : ∀ p : Vec k 2,p≠0 → P.matrix p≠0) (b : Fin 2 → Poly k 2) (hb : ∀ i,(b i).IsHomogeneous 2) (H : Poly k 2)
    (model : ∀ a y, eval (Fin.append a y) F = dot a (MovingEightPair.output b H y)+MovingEightPair.remainder P y)
    (h : Vec k 8) (small : (hessian F h).rank≤2) : h 3=0 ∧ h 4=0 ∧ h 5=0 := by
  have p : (![h 3,h 4] : Vec k 2)=0 := by
    by_contra nz
    have := rank_at_nonzero_normal hom P all b H model h nz
    omega
  refine ⟨congrFun p 0,congrFun p 1,?_⟩
  have vanish (i j) : eval (0 : Vec k 2) (pderiv j (b i))=0 := by
    simpa using (show (pderiv j (b i)).IsHomogeneous 1 from (hb i).pderiv).eval_smul (0:k) 0
  have constant (i j) : constantCoeff (pderiv j (b i))=0 := by simpa using vanish i j
  by_contra nw
  let J := movingEightOutputJacobian b H (0 : Vec k 2) (h 5)
  have minor : (J.submatrix Fin.castSucc Fin.castSucc).det≠0 := by
    simpa [J,det_fin_two,movingEightOutputJacobian,constant] using mul_ne_zero nw nw
  have cap := shift_rank hom P b H model h
  rw [p] at cap
  have two := minor_two J _ _ minor
  change 2≤(movingEightOutputJacobian b H 0 (h 5)).rank at two
  omega

/-- Rank at most four cuts at least one equation on the original
eight displacements. For fixed p with first coordinate nonzero, a
two-by-two output minor is linear in w with nonzero leading coefficient. -/
theorem rank_four_codim {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2)
    (all : ∀ p : Vec k 2,p≠0 → P.matrix p≠0) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (model : ∀ a y, eval (Fin.append a y) F = dot a (MovingEightPair.output b H y)+MovingEightPair.remainder P y) :
    codimAtLeast {h | (hessian F h).rank≤4} 1 := by
  let derivative (i : Fin 2) := rename (![3,4] : Fin 2 → Fin 8) (pderiv 1 (b i))
  let D : Poly k 8 := derivative 0*X 4-X 3*(X 5+derivative 1)
  have val (h : Vec k 8) : eval h D =
      eval ![h 3,h 4] (pderiv 1 (b 0))*h 4-h 3*(h 5+eval ![h 3,h 4] (pderiv 1 (b 1))) := by
    have same : h ∘ (![3,4] : Fin 2 → Fin 8)=![h 3,h 4] := by funext i; fin_cases i <;> rfl
    simp [D,derivative,eval_rename,same]
  have nz : D≠0 := by
    let h : Vec k 8 := ![0,0,0,1,0,1-eval (![1,0] : Vec k 2) (pderiv 1 (b 1)),0,0]
    intro z
    have eq := (val h).symm.trans (z ▸ map_zero (eval h))
    simp [h] at eq
  apply Or.inr
  refine ⟨by decide,(affineDim_mono (T:={h | eval h D=0}) ?_).trans (affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=7) nz))⟩
  intro h low
  change (hessian F h).rank≤4 at low
  change eval h D=0
  rw [val]
  let p : Vec k 2 := ![h 3,h 4]
  by_cases np : p=0
  · have zero₀ : h 3=0 := congrFun np 0
    have zero₁ : h 4=0 := congrFun np 1
    simp [zero₀,zero₁]
  let J := movingEightOutputJacobian b H p (h 5)
  by_contra ne
  have det : (J.submatrix Fin.castSucc (![1,2] : Fin 2 → Fin 3)).det≠0 := by 
    simpa [J,p,det_fin_two,movingEightOutputJacobian] using ne
  have cap := shift_rank hom P b H model h
  have two := minor_two J _ _ det
  have one := pencil_rank all np
  change 2*J.rank+(P.matrix p).rank≤(hessian F h).rank at cap
  omega

end DimensionGrowth.MovingEightOpposite
