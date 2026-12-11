/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightZeroCentreSupport
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRegularRows
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair

/-! Fifth-scale estimates for the zero and regular centres of the moving-pencil count in eight
effective variables. The effective table uses the original joint displacement and frequency. It
can be pulled back along the quotient at the chosen prime. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingEightPair
open MovingEightZeroCentre (zeroSlicedSum)

private def centreRow : Fin 3 → ℝ × ℕ := ![(4,0),(9/2,4),(5,6)]

/-- The two terms of the nonopposite transform away from its nonzero
singular directions fit one uniform table at the fifth scale. -/
theorem zeroRegular_fitsFifth :
    ∃ d, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (F : Poly k 8)
      (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2),
      F.IsHomogeneous 3 → (∀ i,(b i).IsHomogeneous 2) → H.IsHomogeneous 2 → H ≠ 0 →
      (∀ a y,eval (Fin.append a y) F=dot a (output b H y)+remainder P y) →
      (b=0 ∨ ¬∃ v,compatibleBinary b H v) → ∀ (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠2 →
      fitsFifth (n:=8) (fun z : Vec k 16 ↦ zeroSlicedSum ψ F P b H (front (n:=8) z) (back (m:=8) z) +
        regularSum ψ F P b H (front (n:=8) z) (back (m:=8) z)) 12 d := by
  obtain ⟨c,complex⟩ := MovingEightZeroCentre.exceptional_complexity
  let bound := c+24
  refine ⟨16+3*(16+bound)+3,?_⟩
  intro k _ _ _ _ F P b H hom hb hH nz model frame ψ nt odd
  let ι := algebraMap k (Alg k)
  let P' := extendPencil ι P
  let Z := MovingEightZeroCentre.exceptional (MvPolynomial.map ι F) P' (fun i ↦ MvPolynomial.map ι (b i)) (MvPolynomial.map ι H)
  let S : Fin 3 → Set (Vec (Alg k) 16) := ![Set.univ,identityFreeLocus (Alg k),Z ∪ identityFlatLocus P']
  have zc : complexity Z c := complex (Alg k) _ _ _ _ (hom.map ι) (fun i ↦ (hb i).map ι) (hH.map ι)
  apply fitsFifth_of_finiteSupports (n:=8) (b:=bound) centreRow S _ 12
  · intro i; fin_cases i <;> norm_num [centreRow]
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · let whole : Chart (Alg k) 16 := ⟨[],[]⟩
      exact ⟨by dsimp [bound]; omega,[whole],by simp [bound],by simp [whole,Chart.bounded],by simp [S,whole,Chart.carrier]⟩
    · exact identityFreeLocus_complexity.enlarge (Nat.le_add_left ..)
    · exact complexity_union_add zc (identityFlatLocus_complexity P')
  · intro i
    fin_cases i
    · exact Or.inr ⟨by decide,by simp [S,centreRow,affineDim_univ]⟩
    · exact identityFreeLocus_codim
    · exact codimAtLeast_union (MovingEightZeroCentre.exceptional_codim ..) (identityFlatLocus_codim ..)
  · intro z
    let h : Vec k 8 := front (n:=8) z
    let l : Vec k 8 := back (m:=8) z
    have pack : Fin.append h l=z := Fin.append_castAdd_natAdd
    obtain ⟨za,zsmall⟩ := MovingEightZeroCentre.zeroSlicedSum_rows hom P b H hb hH model ψ nt h l
    obtain ⟨ra,rmid,rsmall⟩ := regular_rows hom P b H hb hH nz model frame ψ nt odd h l
    rw [pack] at zsmall rmid rsmall
    let q := residueSize k
    have qone : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
    have m : q^4 ≤ q^(9/2:ℝ) := by
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le qone (by norm_num)
    have triangle := norm_add_le (zeroSlicedSum ψ F P b H h l) (regularSum ψ F P b H h l)
    by_cases deep : geomGrid (Z ∪ identityFlatLocus P') z
    · refine ⟨2,deep,?_⟩
      change _ ≤ 12*q^(5:ℝ)
      rw [Real.rpow_ofNat]
      linarith [show 0 ≤ q^5 by positivity]
    have offZ : z ∉ MovingEightZeroCentre.exceptional F P b H := fun hz ↦
      deep (Or.inl (MovingEightZeroCentre.exceptional_extend ι F P b H z hz))
    have zbound := zsmall offZ
    by_cases free : geomGrid (identityFreeLocus (Alg k)) z
    · refine ⟨1,free,?_⟩
      have gain := rmid (fun hz ↦ deep (Or.inr hz))
      change _ ≤ 12*q^(9/2:ℝ)
      linarith
    · refine ⟨0,Set.mem_univ _,?_⟩
      have gain := rsmall free
      change _ ≤ 12*q^(4:ℝ)
      rw [Real.rpow_ofNat]
      linarith [show 0 ≤ q^4 by positivity]


/-- Pull the singular-direction contribution back to the original frequency.
It vanishes off the image of the dual quotient map. -/
def liftedSingularSum {k : Type} [Field k] [Fintype k] {n : ℕ} (L : Vec k n →ₗ[k] Vec k 8)
    (R : Vec k 8 →ₗ[k] Vec k n) (e : Vec k 8 ≃ₗ[k] Vec k 8) (ψ : AddChar k ℂ) (G : Poly k 8)
    (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k n) : ℂ :=
  let v := quotientFourierFrequency R l
  if quotientFourierFrequency L v = l then
    (Fintype.card k:ℂ)^(n-8) * singularSum ψ (linearPullback e.toLinearMap G) P b H
      (e.symm (L h)) (quotientFourierFrequency e.toLinearMap v)
  else 0

/-- The part of the original two-endpoint transform supported on the zero
centre and on regular directions of the binary pencil. -/
@[expose] def zeroRegularKernel {k : Type} [Field k] [Fintype k] {n f t : ℕ}
    (E : Endpoint k 8 f t) (L : Vec k n →ₗ[k] Vec k 8) (R : Vec k 8 →ₗ[k] Vec k n)
    (e : Vec k 8 ≃ₗ[k] Vec k 8) (ψ : AddChar k ℂ) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (z : Vec k (n+n)) : ℂ :=
  scalarPiece ψ (linearPullback L E.F) (L ⁻¹' {x | geomGrid E.openSet x})
    (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z) -
    liftedSingularSum L R e ψ E.F P b H (front z) (back z)

/-- At a residue prime with an adapted frame, the actual two-endpoint
nonopposite transform in any original coordinates, after subtraction of
only the singular directions, satisfies the fifth-scale Poisson budget. -/
theorem original_sub_singular_fitsFifth (n : ℕ) :
    ∃ d, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {f t : ℕ}
      (E : Endpoint k 8 f t) (e : Vec k 8 ≃ₗ[k] Vec k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
      (H : Poly k 2), E.F.IsHomogeneous 3 → (∀ i,(b i).IsHomogeneous 2) → H.IsHomogeneous 2 → H≠0 →
      (∀ a y,eval (e (Fin.append a y)) E.F=dot a (output b H y)+remainder P y) →
      (∀ x,geomGrid E.openSet (e x) ↔ onOpen P H (back (m:=3) x)) →
      (b=0 ∨ ¬∃ v,compatibleBinary b H v) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠2 →
      ∀ (L : Vec k n →ₗ[k] Vec k 8) (R : Vec k 8 →ₗ[k] Vec k n), (∀ v, L (R v)=v) →
      fitsFifth (zeroRegularKernel E L R e ψ P b H) 12 d := by
  obtain ⟨c,centre⟩ := zeroRegular_fitsFifth
  obtain ⟨d,pull⟩ := fitsFifth_quotientPullback 8 n c
  refine ⟨d,?_⟩
  intro k _ _ _ _ f t E e P b H cube hb hH nz model mask frame ψ nt odd L R sectionEq
  let F := linearPullback e.toLinearMap E.F
  let D := (quotientFourierFrequency L).comp (quotientFourierFrequency e.symm.toLinearMap)
  let S := {x | geomGrid E.openSet x}
  let keep (_ _ : Vec k 8) (a r : k) := a*r*(a+r)≠0
  have onto : Function.Surjective L := fun y ↦ ⟨R y,sectionEq y⟩
  have rank : Module.finrank k L.ker=n-8 := by
    have dim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fin_fun,Module.finrank_fin_fun] at dim
    omega
  have adapted (a y) : eval (Fin.append a y) F=dot a (output b H y)+remainder P y :=
    (eval_linearPullback _ _ _).trans (model a y)
  have ht {m : ℕ} (x y : Vec k m) : front (n:=m) (Fin.append x y)=x := funext (Fin.append_left x y)
  have tl {m : ℕ} (x y : Vec k m) : back (m:=m) (Fin.append x y)=y := funext (Fin.append_right x y)
  unfold zeroRegularKernel
  apply pull k (e.symm.toLinearMap.comp L) D (e.symm.surjective.comp onto) 12 _ _ (by norm_num)
    (centre k F P b H (homogeneous_linearPullback _ cube) hb hH nz adapted frame ψ nt odd)
  · intro h v
    let w := quotientFourierFrequency e.symm.toLinearMap v
    have read : quotientFourierFrequency R (D v)=w := quotientFourierFrequency_section L R sectionEq w
    have restore : quotientFourierFrequency e.toLinearMap w=v :=
      quotientFourierFrequency_section e.symm.toLinearMap e.toLinearMap e.symm_apply_apply v
    have inRange : quotientFourierFrequency L (quotientFourierFrequency R (D v))=D v := by rw [read]; rfl
    have scalars := (scalarPiece_surjectivePullback ψ nt L R sectionEq E.F S keep h (D v)).1 inRange
    rw [read,rank,←original_pair_scalarPiece E ψ] at scalars
    have hit : quotientFourierFrequency L w = D v := rfl
    simp only [ht,tl,liftedSingularSum,read,ite_eq_left hit,restore]
    rw [scalars,original_split E cube e P b H hb hH model mask ψ nt]
    simp only [restore,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,F]
    ring
  · intro h l outside
    let w := quotientFourierFrequency R l
    have bad : quotientFourierFrequency L w≠l := by
      intro eq
      apply outside
      refine ⟨quotientFourierFrequency e.toLinearMap w,?_⟩
      change quotientFourierFrequency L (quotientFourierFrequency e.symm.toLinearMap _) = l
      rw [quotientFourierFrequency_section e.toLinearMap e.symm.toLinearMap e.apply_symm_apply,eq]
    have scalars := (scalarPiece_surjectivePullback ψ nt L R sectionEq E.F S keep h l).2 bad
    change quotientFourierFrequency L (quotientFourierFrequency R l) ≠ l at bad
    simp only [ht,tl,liftedSingularSum,ite_eq_right bad,sub_zero]
    exact scalars

end DimensionGrowth.MovingEightPair
