/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightAdaptedRayBudget
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRationalRay
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreRankTwo
import Mathlib.Tactic

/-! Uniform fifth-scale budgets for the full singular-direction part of the moving-pencil count in
eight effective variables, in the original sixteen displacement-frequency coordinates. -/

public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingEightPair
open MovingEightRayFrame

/-- One uniform budget works for every rational direction. The primal and
Fourier variables use the inverse and transpose of the adapted frame. -/
theorem oneRay_fitsFifth : ∃ d, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2), F.IsHomogeneous 3 → P.regular →
    P.minRank 1 → (∀ i,(b i).IsHomogeneous 2) → H.IsHomogeneous 2 → H≠0 →
    (∀ a y,eval (Fin.append a y) F=dot a (output b H y)+remainder P y) →
    ∀ (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠2 → ∀ γ : Point k 2,
    fitsFifth (n:=8) (fun z ↦ oneRaySum ψ F P b H (front (n:=8) z) (back (m:=8) z) γ) 19 d := by
  obtain ⟨d,pull⟩ := fitsFifth_quotientPullback 8 8 1564
  refine ⟨d,?_⟩
  intro k _ _ _ _ F P b H hom reg rank hb hH nz form ψ nt odd γ
  let N := normalBasisOf γ
  let W := binaryBasisOf P γ
  let e := ambient N W
  let Q := pencil N W P
  have member := adaptedMember P γ
  have positive : 1≤Q.M₀.rank := member.1 ▸ rank _ γ.rep_ne_zero
  have axis := MovingEightRaySupports.adapted_fitsFifth (homogeneous_linearPullback e.toLinearMap hom) Q
    (preserves_regular N W P reg) positive member.2.2 (movingOutput N b) (baseForm N H)
    (pullForms_hom _ _ _ _ hb) (homogeneous_linearPullback N.toLinearMap hH) (baseForm_ne N H nz)
    (model N W F P b H form) ψ nt odd
  let dual := (transpose e).symm
  apply pull k e.symm.toLinearMap dual.toLinearMap e.symm.surjective 19 _ _ (by norm_num) axis
  · intro h v
    have eq := rationalRay_eq ψ F P b H h (dual v) γ
    change oneRaySum ψ F P b H h (dual v) γ=MovingEightSingularDirection.raySlicedSum ψ _ _ _ _ (e.symm h) (transpose e (dual v)) at eq
    rw [show transpose e (dual v)=v from (transpose e).apply_symm_apply v] at eq
    have ht (x y : Vec k 8) : front (n:=8) (Fin.append x y)=x := funext (Fin.append_left x y)
    have tl (x y : Vec k 8) : back (m:=8) (Fin.append x y)=y := funext (Fin.append_right x y)
    simp only [ht,tl,show (8:ℕ)-8=0 from rfl,pow_zero,one_mul]
    exact eq
  · intro h l outside
    exact False.elim (outside (dual.surjective l))

private theorem zero_budget (k : Type) [Field k] [Fintype k] : fitsFifth (n:=8) (fun _ : Vec k 16 ↦ (0:ℂ)) 0 16 := by
  let whole : Chart (Alg k) 16 := ⟨[],[]⟩
  have cap : complexity (Set.univ : Set (Vec (Alg k) 16)) 16 :=
    ⟨le_rfl,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
  refine ⟨[(0,0)],by decide,by norm_num,fun _ ↦ Set.univ,?_,?_⟩
  · intro a ha
    obtain rfl : a=(0,0) := by simpa using ha
    exact ⟨cap,Or.inr ⟨by decide,by simp [affineDim_univ]⟩⟩
  · intro x; exact ⟨(0,0),by simp,Set.mem_univ _,by simp⟩

private theorem sum_budget {k ι : Type} [Field k] [Fintype k] (D : Finset ι) (G : ι → Vec k 16 → ℂ) (b : ℕ)
    (each : ∀ i,fitsFifth (n:=8) (G i) 19 b) :
    fitsFifth (n:=8) (fun x ↦ ∑ i ∈ D,G i x) (19*D.card) (16+D.card*b) := by
  induction D using Finset.induction_on with
  | empty => simpa using zero_budget k
  | insert i D fresh ih =>
    have combined := fitsFifth_add (by norm_num : (0:ℝ)≤19) (by positivity : (0:ℝ)≤19*D.card) (each i) ih
    simp only [Finset.sum_insert fresh,Finset.card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one,Nat.add_mul,Nat.one_mul]
    convert combined using 1 <;> ring

/-- The complete nonzero singular-centre contribution has constant 76,
summing the at most four rational zeros of the binary quartic H·det(M). -/
theorem singular_fitsFifth : ∃ d, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2), F.IsHomogeneous 3 → P.regular →
    P.minRank 1 → (∀ i,(b i).IsHomogeneous 2) → H.IsHomogeneous 2 → H≠0 →
    (∀ a y,eval (Fin.append a y) F=dot a (output b H y)+remainder P y) →
    ∀ (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠2 →
    fitsFifth (n:=8) (fun z ↦ singularSum ψ F P b H (front (n:=8) z) (back (m:=8) z)) 76 d := by
  obtain ⟨b₀,ray⟩ := oneRay_fitsFifth
  refine ⟨16+4*b₀,?_⟩
  intro k _ _ _ _ F P b H hom reg rank hb hH nz form ψ nt odd
  let D := singularRays P H
  let G (γ : Point k 2) (z : Vec k 16) := oneRaySum ψ F P b H (front (n:=8) z) (back (m:=8) z) γ
  have count : D.card≤4 := singularRays_card P reg H hH nz
  have total := sum_budget D G b₀ (ray k F P b H hom reg rank hb hH nz form ψ nt odd)
  have price : 19*(D.card:ℝ)≤76 := by
    have : (D.card:ℝ)≤4 := by exact_mod_cast count
    linarith
  have cost : 16+D.card*b₀≤16+4*b₀ := Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _
  have eq : (fun z : Vec k 16 ↦ singularSum ψ F P b H (front (n:=8) z) (back (m:=8) z)) = fun z ↦ ∑ γ ∈ D,G γ z :=
    funext fun z ↦ singularSum_eq_rays ψ F P b H hH _ _
  rw [eq]
  exact (total.monoConstant price).enlarge cost

end DimensionGrowth.MovingEightPair
