/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRankTwoActiveRay
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreRankTwo
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The two parts of the marked hyperplane in the binary centre plane,
using its actual zero vector and the punctured line in the original sum. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open MaskedRay Pencil MovingRadical MovingEightPair

theorem pencilRankTwo_markedRay (m : ℕ) (seven : 7≤m) : ∃ B : ℕ,
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],3≤Fintype.card k →
    ∀ (P : Pencil k m) (F : Poly k (m+2)),F.IsHomogeneous 3 → effective F=m+2 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    P.M₁.rank=2 → radicalRestriction P.M₁ (fun i ↦ eval ![0,1] (P.b i))≠0 →
    ∀ (M : Vec k 2 → Prop), (∀ (c : k), c≠0 → ∀ t,M (c • t) ↔ M t) → (∀ t,M t → t 0≠0) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=m+2) (fun z ↦
      scalarPiece ψ F {x | M (back (m:=m) (n:=2) x)} (fun h x b r ↦ b*r*(b+r)≠0 ∧
        let t := back (m:=m) (n:=2) (x+(r/(b+r)) • h); t 0=0 ∧ t≠0) (front z) (back z)) 2 B := by
  obtain ⟨B,ray⟩ := pencilRankTwo_activeRay m seven
  refine ⟨B,?_⟩
  intro k _ _ _ _ card P F hom full model rank active M radial off ψ nt
  let q := (![0,1] : Vec k 2)
  have nq : q≠0 := fun zero ↦ one_ne_zero (congrFun zero 1)
  let γ := Projectivization.mk k q nq
  let O : EndpointOpen k := ⟨M,fun yes ↦ off 0 yes rfl,fun t _ na ↦ radial _ na t⟩
  obtain ⟨c,scale⟩ := Projectivization.exists_smul_eq_mk_rep k q nq
  change (c:k) • q=γ.rep at scale
  have eq : P.matrix γ.rep=(c:k) • P.M₁ := by
    rw [←scale,P.matrix_smul]
    simp [q,Pencil.matrix]
  have rk : (P.matrix γ.rep).rank=2 := by
    rw [eq,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero c.ne_zero),rank]
  let v : Vec k m := fun i ↦ eval q (P.b i)
  have output : (fun i ↦ eval γ.rep (P.b i))=(c:k)^2 • v := funext fun i ↦ by
    rw [←scale,(P.bquad i).eval_smul];rfl
  have live : radicalRestriction (P.matrix γ.rep) (fun i ↦ eval γ.rep (P.b i))≠0 := by
    intro gone
    apply active
    ext a
    have ker : a.val ∈ (P.matrix γ.rep).mulVecLin.ker := by
      change (P.matrix γ.rep)*ᵥa.val=0
      rw [eq,smul_mulVec,show P.M₁*ᵥa.val=0 from a.property,smul_zero]
    have z := congrArg (fun (g : Dual k (P.matrix γ.rep).mulVecLin.ker) ↦ g ⟨a.val,ker⟩) gone
    change (fun i ↦ eval γ.rep (P.b i)) ⬝ᵥ a.val=0 at z
    rw [output,smul_dotProduct,smul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ c.ne_zero)
  have test (t : Vec k 2) : onRay γ t ↔ t 0=0 ∧ t≠0 := by
    simp only [onRay,γ,Projectivization.submodule_mk,Submodule.mem_span_singleton]
    constructor
    · rintro ⟨nt,a,eq⟩
      exact ⟨by simpa [q] using (congrFun eq 0).symm,nt⟩
    · rintro ⟨z,nt⟩
      refine ⟨nt,t 1,?_⟩
      funext i;fin_cases i <;> simp [q,z]
  have gone : γ∈deletedDirections O := (mem_deletedDirections O γ).mpr (fun h ↦
    off γ.rep h (by rw [←scale];simp [q]))
  simpa only [deletedOneRay,O,EndpointOpen.mask,test] using ray k card P F hom full model O γ gone rk live ψ nt

theorem pencil_hyperplaneCentre_split {k : Type} [Field k] [Fintype k] {m : ℕ}
    (ψ : AddChar k ℂ) (F : Poly k (m+2)) (M : Vec k 2 → Prop) (h w : Vec k (m+2)) :
    let Q := {x | M (back (m:=m) (n:=2) x)}
    let p (x : Vec k (m+2)) (b r : k) := back (m:=m) (n:=2) (x+(r/(b+r)) • h)
    scalarPiece ψ F Q (fun _ x b r ↦ b*r*(b+r)≠0 ∧ p x b r 0=0) h w =
      zeroOn ψ F M h w+scalarPiece ψ F Q (fun _ x b r ↦ b*r*(b+r)≠0 ∧ p x b r 0=0 ∧ p x b r≠0) h w := by
  intro Q p
  unfold zeroOn scalarPiece phaseSum
  rw [←mul_add,←Finset.sum_add_distrib]
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl;intro b _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro r _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro x _
  dsimp only [Q,p,Set.mem_ofPred_eq]
  by_cases zero : back (m:=m) (n:=2) (x+(r/(b+r)) • h)=0 <;> simp [zero]

end DimensionGrowth
