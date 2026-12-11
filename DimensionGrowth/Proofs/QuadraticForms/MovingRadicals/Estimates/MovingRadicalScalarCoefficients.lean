/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalPlaneCoefficients
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalSingleScalar
import all DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalSingleScalar

/-! Outside the constant and first-order identities in the original
gradient shift, at most two values of the scale can make both direction
polynomials vanish. Each scale has at most q original live scalar pairs. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay
variable {k : Type} [Field k] [Fintype k]

@[expose] def denseRayCoefficients (Q : Pencil k 6) (v D : Vec k 6) (l e : Vec k 2) : Prop :=
  ∀ q : Vec k 2,eval q (rayLinearForm Q v l)=0 ∧ eval q (rayLinearForm Q D e)=0 ∧ eval q (rayInverseForm Q v)=0

theorem planeExceptionalScales (Q : Pencil k 6) (v D : Vec k 6) (l e : Vec k 2)
    (outside : ¬denseRayCoefficients Q v D l e) :
    let Bad := univ.filter fun u : k ↦ rayLinearForm Q (v+u • D) (l+u • e)=0 ∧ rayInverseForm Q (v+u • D)=0
    Bad.card≤2 := by
  intro Bad
  change ¬∀ q : Vec k 2,eval q (rayLinearForm Q v l)=0 ∧ eval q (rayLinearForm Q D e)=0 ∧ eval q (rayInverseForm Q v)=0 at outside
  push Not at outside
  obtain ⟨q,bad⟩ := outside
  let A := Q.matrix q
  let b := fun i ↦ eval q (Q.b i)
  let L (v : Vec k 6) (l : Vec k 2) := 2*A.det*dot l q-dot b (A.adjugate *ᵥ v)
  let R (v : Vec k 6) := dot v (A.adjugate *ᵥ v)
  have asDot {n : ℕ} (x y : Vec k n) : dot x y=x ⬝ᵥ y := rfl
  have linear (u : k) : L (v+u • D) (l+u • e)=L v l+L D e*u := by
    simp only [L,asDot];rw [add_dotProduct,smul_dotProduct,mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul];simp only [smul_eq_mul];ring
  let cross := dot v (A.adjugate *ᵥ D)+dot D (A.adjugate *ᵥ v)
  have inv (u : k) : R (v+u • D)=R v+cross*u+R D*u^2 := by
    simp only [R,cross,asDot];simp only [mulVec_add,mulVec_smul,dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul];ring
  let f : Polynomial k := .C (L v l)+.C (L D e)*.X
  let g : Polynomial k := .C (R v)+.C cross*.X+.C (R D)*.X^2
  have vals (u) (hit : u∈Bad) : f.eval u=0 ∧ g.eval u=0 := by
    obtain ⟨lh,rh⟩ := (mem_filter.mp hit).2
    obtain ⟨le,re⟩ := rayCoefficient_values Q (v+u • D) (l+u • e) q
    rw [lh,map_zero] at le
    rw [rh,map_zero] at re
    change 0=L _ _ at le
    change 0=R _ at re
    simpa only [f,g,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow,linear,inv] using And.intro le.symm re.symm
  have count (h : Polynomial k) (nz : h≠0) (degree : h.natDegree≤2) (roots : ∀ u∈Bad,h.eval u=0) : Bad.card≤2 :=
    (card_le_card (t:=h.roots.toFinset) (fun u hu ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr (roots u hu)))).trans
      ((Multiset.toFinset_card_le _).trans (h.card_roots'.trans degree))
  by_cases nz : f≠0
  · exact count f nz (by dsimp [f];compute_degree;omega) fun u hu ↦ (vals u hu).1
  apply count g _ (by dsimp [g];compute_degree) (fun u hu ↦ (vals u hu).2)
  intro zero
  have h₀ := congrArg (fun p : Polynomial k ↦ p.coeff 0) (not_ne_iff.mp nz)
  have h₁ := congrArg (fun p : Polynomial k ↦ p.coeff 1) (not_ne_iff.mp nz)
  have h₂ := congrArg (fun p : Polynomial k ↦ p.eval 0) zero
  simp [f] at h₀ h₁
  simp [g] at h₂
  exact bad ((rayCoefficient_values Q v l q).1.trans h₀) ((rayCoefficient_values Q D e q).1.trans h₁) ((rayCoefficient_values Q v l q).2.trans h₂)

theorem livePairs_overScales (S : Finset k) :
    (univ.filter fun a : Vec k 2 ↦ a 0*a 1*(a 0+a 1)≠0 ∧ pairScale a∈S).card≤S.card*Fintype.card k := by
  let f (a : Vec k 2) := (pairScale a,a 0)
  have c := card_le_card_of_injOn (s:=univ.filter fun a : Vec k 2 ↦ a 0*a 1*(a 0+a 1)≠0 ∧ pairScale a∈S)
    (f:=f) (t:=S ×ˢ univ) (fun a ha ↦ mem_product.mpr ⟨(mem_filter.mp ha).2.2,mem_univ _⟩) (fun a ha b hb eq ↦
      first_injective a b (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1 (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  simpa only [card_product,card_univ] using c

end DimensionGrowth.MovingRadical
