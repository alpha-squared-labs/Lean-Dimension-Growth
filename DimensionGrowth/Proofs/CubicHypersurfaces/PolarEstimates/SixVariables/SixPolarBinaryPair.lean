/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryGauss
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.PairedEndpointQuadraticSlices
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts

/-! The five free coordinates are summed over the original finite
field. On the resulting rational ternary pair incidence the nonsingular
binary block already meets the ten-variable Fourier budget. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

private theorem original_pair_scalarPiece {n f t : ℕ} (E : Endpoint k n f t) (ψ : AddChar k ℂ) (h l : Vec k n) :
    E.original ψ h l true=scalarPiece ψ E.F {x | geomGrid E.openSet x} (fun _ _ b r ↦ b*r*(b+r)≠0) h l := by
  classical
  have norm : (Fintype.card k:ℂ)^(-2:ℤ)=(Fintype.card k:ℂ)⁻¹^2 := by rw [_root_.zpow_neg,zpow_ofNat,inv_pow]
  unfold Endpoint.original scalarPiece
  simp only [ite_true,true_implies,norm]
  apply congrArg ((Fintype.card k:ℂ)⁻¹^2*·)
  apply Finset.sum_congr rfl;intro b _
  apply Finset.sum_congr rfl;intro r _
  have scalar : scalars true b r ↔ b*r*(b+r)≠0 := by simp [scalars,and_assoc]
  by_cases src : scalars true b r
  · rw [ite_eq_left src]
    apply congrArg (fun U ↦ phaseSum ψ U (fun x ↦ b*eval x E.F+r*eval (x+h) E.F+dot l x))
    ext x
    exact ⟨fun hx ↦ ⟨hx,scalar.mp src⟩,And.left⟩
  · rw [ite_eq_right src]
    have zero := mt scalar.mpr src
    simp [phaseSum,zero]

namespace SixPolarBinaryModel

/-- In a ground-field frame the scalar transform on the ternary open is
the sum of the regular and zero binary traces. -/
theorem scalarPiece_split (M : SixPolarBinaryModel k) (F : Poly k 10)
    (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3)))
    (form : ∀ a w x,eval (e.symm (a,Fin.append w x)) F=dot a (M.ternary.mapValue x)+M.tailValue w x)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k 10) :
    let d := (e h).1
    let hw : Vec k 2 := front (e h).2
    let p : Vec k 3 := back (e h).2
    let v := normalCovector e l
    let w : Vec k 2 := front (tangentCovector e l)
    let Λ : Vec k 3 := back (tangentCovector e l)
    scalarPiece ψ F {y | M.ternary.mapValue (back (m:=2) (e y).2)≠0} (fun _ _ b r ↦ b*r*(b+r)≠0) h l=M.regularTransform ψ p Λ v d hw w+M.zeroTransform ψ p Λ v d hw w := by
  classical
  intro d hw p v w Λ
  let N := M.ternary
  let H (z : Vec k (2+3)) := N.mapValue (back z)
  let G (z : Vec k (2+3)) := M.tailValue (front z) (back z)
  let O := {z : Vec k (2+3) | H z≠0}
  have vals (a z) : eval (e.symm (a,z)) F=dot a (H z)+G z := by
    have eq := form a (front (m:=2) z) (back (m:=2) z)
    rw [show Fin.append (front (m:=2) z) (back (m:=2) z)=z from Fin.append_castAdd_natAdd ..] at eq
    exact eq
  change scalarPiece ψ F {y | (e y).2∈O} _ h l=_
  rw [normalPair_sumCoordinatesOn F e O H G vals ψ nt,
    ←M.coreTrace_split ψ nt p Λ v d hw w]
  have pos : (Fintype.card k:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [show (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^5=(Fintype.card k:ℂ)^3 by field_simp]
  apply congrArg ((Fintype.card k:ℂ)^3*·)
  let X := twoEndpointFiber N p v
  let pack := scalarCentreEquiv (k:=k) (t:=3)
  let S := M.slice ψ d hw w p Λ
  have grid : ∑ z∈(Set.toFinite X).toFinset,S z=∑ z,if z∈X then S z else 0 := by
    rw [←Finset.sum_filter];apply Finset.sum_congr _ (fun _ _ ↦ rfl);ext;simp [X]
  change _=∑ z∈(Set.toFinite X).toFinset,S z
  rw [grid,←pack.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro b _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro r _
  let frame := splitEndpointCoordinates k 2 3
  rw [←frame.symm.toEquiv.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl;intro x _
  let z := pack (b,r,x)
  have first : front z=x := funext fun i ↦ Fin.append_left _ _ i
  have bs : back z 0=b := Fin.append_right x ![b,r] (0:Fin 2)
  have rs : back z 1=r := Fin.append_right x ![b,r] (1:Fin 2)
  have head (a : Vec k 2) : front (frame.symm (a,x))=a := funext (Fin.append_left a x)
  have tail (a : Vec k 2) : back (frame.symm (a,x))=x := funext (Fin.append_right a x)
  have ph (a : Vec k 2) : front (frame.symm (a,x)+(e h).2)=a+hw := funext fun i ↦
    congrArg (·+hw i) (congrFun (head a) i)
  have pt (a : Vec k 2) : back (frame.symm (a,x)+(e h).2)=x+p := funext fun i ↦
    congrArg (·+p i) (congrFun (tail a) i)
  have cov (a : Vec k 2) : dot (tangentCovector e l) (frame.symm (a,x))=dot w a+dot Λ x := by
    change (tangentCovector e l) ⬝ᵥ Fin.append a x=_
    rw [dotProduct,Fin.sum_univ_add (a:=2) (b:=3)]
    simp only [Fin.append_left,Fin.append_right];rfl
  have act (a : Vec k 2) : (((frame.symm (a,x)∈O ∧ frame.symm (a,x)+(e h).2∈O) ∧ b*r*(b+r)≠0) ∧
      b • H (frame.symm (a,x))+r • H (frame.symm (a,x)+(e h).2)= -normalCovector e l) ↔ z∈X := by
    change (((H (frame.symm (a,x))≠0 ∧ H (frame.symm (a,x)+(e h).2)≠0) ∧ _) ∧ _) ↔
      back z 0*back z 1*(back z 0+back z 1)≠0 ∧ N.mapValue (front z)≠0 ∧ N.mapValue (front z+p)≠0 ∧ _
    simp only [H,tail,pt,bs,rs,first]
    tauto
  change _=if z∈X then S z else 0
  simp only [LinearEquiv.coe_toEquiv]
  simp_rw [act]
  by_cases hz : z∈X
  · simp only [hz,ite_true]
    apply Finset.sum_congr rfl;intro a _
    apply congrArg ψ
    change b*G (frame.symm (a,x))+r*(dot d (H (frame.symm (a,x)+(e h).2))+G (frame.symm (a,x)+(e h).2))+
        dot (tangentCovector e l) (frame.symm (a,x))=
      back z 0*M.tailValue a (front z)+back z 1*(dot d (N.mapValue (front z+p))+M.tailValue (a+hw) (front z+p))+
        dot w a+dot Λ (front z)
    simp only [G,H,head,tail,ph,pt,cov,bs,rs,first];ring
  · simp [hz]

/-- Given the descended five-plus-two-plus-three normal model, this is
the original nonopposite sum including both masks, displacement and
frequency. The formula retains the singular block as an exact sum. -/
theorem originalPair_split (M : SixPolarBinaryModel k) (E : Endpoint k 10 6 4)
    (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3)))
    (form : ∀ a w x,eval (e.symm (a,Fin.append w x)) E.F=dot a (M.ternary.mapValue x)+M.tailValue w x)
    (mask : ∀ y,geomGrid E.openSet y ↔ M.ternary.mapValue (back (m:=2) (e y).2)≠0)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k 10) :
    let d := (e h).1
    let hw : Vec k 2 := front (e h).2
    let p : Vec k 3 := back (e h).2
    let v := normalCovector e l
    let w : Vec k 2 := front (tangentCovector e l)
    let Λ : Vec k 3 := back (tangentCovector e l)
    E.original ψ h l true=M.regularTransform ψ p Λ v d hw w+M.zeroTransform ψ p Λ v d hw w := by
  have same : {x | geomGrid E.openSet x}={x | M.ternary.mapValue (back (m:=2) (e x).2)≠0} := Set.ext mask
  rw [original_pair_scalarPiece,same]
  exact M.scalarPiece_split E.F e form ψ nt h l

/-- In the original parameter dimensions for the rational binary model,
its regular contribution costs q^5 off a codimension-three exceptional
set in (p,v) and q^6 everywhere. -/
theorem regularTransform_rows :
    ∃ (C : ℝ) (B : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (M : SixPolarBinaryModel k),
      ringChar k≠2 → ∃ S : Set (Vec (Alg k) (3+5)), complexity S B ∧ codimAtLeast S 3 ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2),
          ‖M.regularTransform ψ p l v d h w‖≤C*residueSize k^6 ∧
          (¬geomGrid S (Fin.append p v) → ‖M.regularTransform ψ p l v d h w‖≤C*residueSize k^5) := by
  obtain ⟨A,pos,low⟩ := regularTransform_dimension 1
  obtain ⟨C,_,high⟩ := regularTransform_dimension 2
  obtain ⟨B,stratum⟩ := twoEndpointStratum_complexity 3 5 2
  refine ⟨max A C,B,pos.trans_le (le_max_left ..),?_⟩
  intro k _ _ M odd
  let K := Alg k
  let ι := algebraMap k K
  let N := M.ternary.geometricModel
  let S := twoEndpointStratum N 2
  have two : (2:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero ι).mpr (Ring.two_ne_zero odd)
  have cod : codimAtLeast S 3 := by
    have sub : S⊆{z : Vec K (3+5) | 2≤affineDim (twoEndpointFiber N (front z) (back z))} :=
      fun z hz ↦ (show affineDim (twoEndpointFiber N (front z) (back z))=2 from hz.2).ge
    rcases fiveTernary_twoEndpoint_codimension N two with empty|⟨r,le⟩
    · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ sub))
    exact Or.inr ⟨r,(affineDim_mono sub).trans le⟩
  refine ⟨S,stratum K N,cod,?_⟩
  intro ψ nt p l v d h w
  let X := twoEndpointFiber N (extendVec ι p) (extendVec ι v)
  have dim : dimAtMost X 2 := fiveTernary_twoEndpoint_dimension N (by decide) _ _
  constructor
  · exact (high k M ψ nt odd p l v d h w dim).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (Nat.cast_nonneg _) _))
  · intro outside
    have small : dimAtMost X 1 := by
      rcases dim with empty|⟨j,hj,le⟩
      · exact Or.inl empty
      refine Or.inr ⟨j,hj,?_⟩
      by_contra ns
      have eq : j=2 := by omega
      apply outside
      have pair : extendVec ι (Fin.append p v)=Fin.append (extendVec ι p) (extendVec ι v) := by
        funext i;cases i using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
      change extendVec ι (Fin.append p v)∈S
      rw [pair]
      change let z := Fin.append (extendVec ι p) (extendVec ι v)
             (twoEndpointFiber N (front z) (back z)).Nonempty ∧ affineDim (twoEndpointFiber N (front z) (back z))=2
      simp only [show front (Fin.append (extendVec ι p) (extendVec ι v))=extendVec ι p from funext (Fin.append_left _ _),
        show back (Fin.append (extendVec ι p) (extendVec ι v))=extendVec ι v from funext (Fin.append_right _ _)]
      change X.Nonempty ∧ affineDim X=2
      have dimTwo : affineDim X=2 := by norm_num [hj,eq]
      refine ⟨?_,dimTwo⟩
      by_contra! empty
      rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at dimTwo
      exact (by decide : (⊥:WithBot ℕ∞)≠2) dimTwo
    exact (low k M ψ nt odd p l v d h w small).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (Nat.cast_nonneg _) _))

end SixPolarBinaryModel
end DimensionGrowth
