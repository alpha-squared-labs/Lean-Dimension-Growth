/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFinitePolarCuts
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankStrata
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import Mathlib.Algebra.MvPolynomial.Funext

/-! Geometric finiteness of the projective locus of small polar rank
gives a uniform list over the original field. Representatives in any
ground-field complement of the vertex are permitted. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

@[expose] def finiteProjectiveLowPolars {K : Type} [Field K] {n : ℕ} (F : Poly K n)
    (U : Submodule K (Vec K n)) : Prop :=
  ∃ V : Submodule K (Vec K n), V≤U ∧ (∀ h∈U,∃ v∈V,polar F h=polar F v) ∧
    ∀ i : Fin n,{z : Vec (Alg K) n | z∈baseSpace V ∧ z i=1 ∧ (hessian (geometric F) z).rank<3}.Finite

private theorem chartOne_complexity (n : ℕ) (k : Type) [Field k] (i : Fin n) :
    complexity {x : Vec k n | x i=1} (n+2) := by
  let T : Chart k n := ⟨[X i - 1],[]⟩
  have deg : (X i - (1:Poly k n)).totalDegree≤1 := (totalDegree_sub ..).trans (max_le (by simp) (by simp))
  have bound : T.bounded 1 := by simp [T,Chart.bounded,deg]
  simpa [T,Chart.carrier,sub_eq_zero,Nat.add_assoc] using Chart.complexity_carrier bound

/-- The cardinality bound depends on the original number of variables only.
The normalized charts are taken after scalar extension, while the returned
quadratic equations and their scalar multiples belong to the ground field. -/
theorem finiteProjectiveLowPolars_uniform (n : ℕ) : ∃ C≥(0:ℝ),∀ (k : Type) [Field k] [CharZero k]
    (F : Poly k n) (U : Submodule k (Vec k n)),F.IsHomogeneous 3 → finiteProjectiveLowPolars F U →
    finiteLowPolarCuts F U C := by
  classical
  obtain ⟨r,rk⟩ := hessianRankLt_complexity n 3
  let a := n+(n+1)+1
  let b := n+2
  let c := b+r+b*r
  obtain ⟨C,unit,bound⟩ := finiteConstructible_card (a+c+a*c) n
  refine ⟨n*C,mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans unit),?_⟩
  rintro k _ _ F U hom ⟨V,sub,represent,finite⟩
  let ι := algebraMap k (Alg k)
  let lift := extendVec (n:=n) ι
  let S (i : Fin n) := {z : Vec (Alg k) n | z∈baseSpace V ∧ z i=1 ∧ (hessian (geometric F) z).rank<3}
  let T (i : Fin n) := {z : Vec k n | z∈V ∧ z i=1 ∧ (hessian F z).rank<3}
  have each (i : Fin n) : CardBound (T i) C := by
    have chart : complexity (S i) (a+c+a*c) :=
      (quadricZeroCentre_linearSpace_complexity (baseSpace V)).inter
        ((chartOne_complexity n (Alg k) i).inter (rk (Alg k) (geometric F) (hom.map _)))
    have up := bound (Alg k) (S i) chart (finite i)
    have maps : Set.MapsTo lift (T i) (S i) := fun z hz ↦
      ⟨Submodule.subset_span ⟨z,hz.1,rfl⟩,by change ι (z i)=1;rw [hz.2.1,map_one],
        by change (hessian (geometric F) (extendVec ι z)).rank<3;rw [geometric,mappedHessian,mappedMatrix_rank];exact hz.2.2⟩
    have inj : Function.Injective lift := fun x y eq ↦ funext fun j ↦ ι.injective (congrFun eq j)
    exact ⟨Set.Finite.of_injOn maps inj.injOn up.1,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ maps inj.injOn up.1)).trans up.2⟩
  let N (i : Fin n) := (each i).1.toFinset.image (polar F)
  let E := (Finset.univ.biUnion N).erase 0
  have card : (E.card:ℝ)≤n*C := calc
    _ ≤ ((Finset.univ.biUnion N).card:ℝ) := by exact_mod_cast Finset.card_erase_le ..
    _ ≤ ∑ i,(N i).card := by exact_mod_cast (Finset.card_biUnion_le (s:=Finset.univ) (t:=N))
    _ ≤ ∑ _i : Fin n,C := by
      push_cast
      apply Finset.sum_le_sum
      intro i _
      have small := (Finset.card_image_le (s:=(each i).1.toFinset) (f:=polar F))
      exact (Nat.cast_le.mpr small).trans ((Set.ncard_eq_toFinset_card _ (each i).1) ▸ (each i).2)
    _ = _ := by simp
  refine ⟨E,card,?_,?_⟩
  · intro Q hQ
    obtain ⟨nz,hQ⟩ := Finset.mem_erase.mp hQ
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨z,_,eq⟩ := Finset.mem_image.mp hi
    exact ⟨eq ▸ cubicPolar_homogeneous hom z,nz⟩
  intro h hu nz low
  change polar F h≠0 at nz
  obtain ⟨v,hv,eq⟩ := represent h hu
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have nv : v≠0 := fun z ↦ nz (eq.trans (by change D v=0;rw [z,map_zero]))
  obtain ⟨i,ni⟩ := Function.ne_iff.mp nv
  let z := (v i)⁻¹ • v
  have scaled : D z=(v i)⁻¹ • D v := D.map_smul .. 
  have eh : hessian F h=hessian F v := by
    rw [←cubicHessianMap_apply hom,←cubicHessianMap_apply hom]
    exact congrArg (quadricHessian k n) eq
  have rz : (hessian F z).rank≤2 := by
    rw [←cubicHessianMap_apply hom,show cubicHessianMap F z=(v i)⁻¹ • cubicHessianMap F v from map_smul ..,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero ni)),cubicHessianMap_apply hom,←eh]
    exact low
  have mem : z∈T i := ⟨V.smul_mem _ hv,by change (v i)⁻¹*v i=1;exact inv_mul_cancel₀ ni,by omega⟩
  have recover : v i • polar F z=polar F h := by
    change v i • D z=polar F h
    rw [scaled,smul_smul,mul_inv_cancel₀ ni,one_smul,eq];rfl
  have net : polar F z∈N i := Finset.mem_image_of_mem _ ((each i).1.mem_toFinset.mpr mem)
  refine ⟨polar F z,Finset.mem_erase.mpr ⟨fun zero ↦ nz (by rw [←recover,zero,smul_zero]),Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,net⟩⟩,
    v i,ni,recover.symm⟩

/-- Geometric finiteness of the small-rank directions gives the original-field
projective bound uniformly over the equations and the singular spaces. -/
theorem finiteProjectiveLowPolars_projective (K : Type) [Field K] [NumberField K] (n m : ℕ)
    (room : m+2≤n) (D : ℝ) (unit : 1≤D) :
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ shortFree F (M*B) ∧ ∃ U : Submodule K (Vec K n),
      finrank K U+m=n ∧ (U:Set _)⊆singularCone F ∧ planeHeight U≤D*B^((n:ℝ)-m-2) ∧ finiteProjectiveLowPolars F U) := by
  obtain ⟨C,cp,list⟩ := finiteProjectiveLowPolars_uniform n
  obtain ⟨M,hm,ct⟩ := finiteLowPolarCuts_projective K n m room D C unit cp
  refine ⟨M,hm,ct.monoFamily ?_⟩
  rintro F B geo ⟨free,U,dim,sing,price,finite⟩
  exact ⟨free,U,dim,sing,price,list K F U geo.1 finite⟩

end DimensionGrowth
