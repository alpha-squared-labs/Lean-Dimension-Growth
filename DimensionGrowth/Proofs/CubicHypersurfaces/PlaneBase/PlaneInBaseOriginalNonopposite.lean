/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseOriginalZeroCentre
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.FlagFieldsOfDefinition

/-! Both centre contributions for `Claim.planeInBase` in the original residue field.
The Hessians in the two endpoint tests are evaluated on the same rank-eight
open. The barycentre split is intrinsic and survives the vertex quotient. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The eight-coordinate nonzero-centre input uses the marked hyperplane
characterized by the low geometric Hessian. -/
@[expose] def PlaneBaseEffectiveNonzeroRows : Prop :=
  ∃ (p₀ b : ℕ) (A : ℝ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
    ∀ F : Poly k 8,F.IsHomogeneous 3 → singularCodim F 3 →
      (geomNormal F 4 4 fun M ↦ containsPlane M.base) →
      ∃ Y : Dual k (Vec k 8), (∀ x,x∈baseSpace Y.ker ↔ (hessian (geometric F) x).rank≤5) ∧
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
        rows (fun z : Vec k (8+8) ↦ scalarPiece ψ F {x | Y x≠0}
          (fun h x b r ↦ b*r*(b+r)≠0 ∧ Y (x+(r/(b+r)) • h)≠0) (front z) (back z))
          [(7/2,0),(4,2)] b A

/-- Lift the two nonzero-centre rows. Each original vertex coordinate adds
one power of q on the annihilator and one dual support condition. -/
theorem planeBase_originalNonzeroCentreRows (eight : PlaneBaseEffectiveNonzeroRows) (n : ℕ) :
    ∃ (p₀ b : ℕ) (A : ℝ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ F : Poly k n,geoForm 3 F → singularCodim F 3 →
      (geomNormal F 4 4 fun M ↦ containsPlane M.base) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
      rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F {x | (hessian F x).rank=8}
        (fun h x b r ↦ b*r*(b+r)≠0 ∧ ¬(hessian F (x+(r/(b+r)) • h)).rank≤5) (front z) (back z))
        (quotientFrequencyTable (n-8) [(7/2,0),(4,2)]) b A := by
  obtain ⟨p,c,A,pos,table⟩ := eight
  obtain ⟨d,lift⟩ := scalarPiece_quotientRows 8 n c
  refine ⟨max 3 p,d,A,pos,?_⟩
  intro k _ _ large F geo cod shape ψ nt
  have tame : 3<ringChar k := (le_max_left ..).trans_lt large
  obtain ⟨_,G,L,onto,eq,geoG,shapeG⟩ := planeBase_residueQuotient F tame geo shape
  have codG := (singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod
  obtain ⟨Y,marked,small⟩ := table k ((le_max_right ..).trans_lt large) G geoG.1 codG shapeG
  obtain ⟨D⟩ := planeBase_originalEndpoint F tame geo shape
  let η := algebraMap k (Alg k)
  have low (x : Vec k n) : Y (L x)=0 ↔ (hessian F x).rank≤5 := by
    have rk : (hessian (geometric G) (extendVec η (L x))).rank=(hessian F x).rank := by
      rw [geometric,mappedHessian,mappedMatrix_rank,eq,cubicHessian_rank_surjectivePullback _ onto geoG.1]
    rw [←rk,←marked]
    change L x∈Y.ker ↔ L x∈planeFieldPoints k (baseSpace Y.ker)
    rw [show planeFieldPoints k (baseSpace Y.ker)=Y.ker from planeFieldPoints_extension (L:=Alg k) Y.ker]
  have opened : L ⁻¹' {x | Y x≠0}={x | (hessian F x).rank=8} := by
    ext x
    change Y (L x)≠0 ↔ _
    exact ⟨fun hx ↦ D.outside x (fun inside ↦ hx ((low x).mpr ((D.marked x).mp inside))),
      fun hi dead ↦ by have lo := (low x).mp dead;change (hessian F x).rank=8 at hi;omega⟩
  let keep := fun (h x : Vec k 8) (b r : k) ↦ b*r*(b+r)≠0 ∧ Y (x+(r/(b+r)) • h)≠0
  have masks : (fun h x ↦ keep (L h) (L x))=fun h x b r ↦ b*r*(b+r)≠0 ∧ ¬(hessian F (x+(r/(b+r)) • h)).rank≤5 := by
    funext h x b r
    apply propext
    dsimp only [keep]
    rw [←map_smul,←map_add]
    exact and_congr_right fun _ ↦ not_congr (low _)
  have original := lift k L onto ψ nt G {x | Y x≠0} keep A _ pos.le (small ψ nt)
  rwa [←eq,opened,masks] at original

@[expose] def planeBase_originalNonoppositeTable (n : ℕ) : List (ℝ × ℕ) :=
  quotientFrequencyTable (n-8) planeBase_zeroCentreTable ++
    quotientFrequencyTable (n-8) [(7/2,0),(4,2)]

/-- All original rows satisfy the one-third-scale displacement budget. -/
theorem planeBase_originalNonoppositeThird {n : ℕ} (room : 8≤n) :
    ∀ a∈planeBase_originalNonoppositeTable n,
      (1+(1:ℝ)/3)*a.1-(1/3)*a.2≤(n:ℝ)-3-1/3 := by
  intro a ha
  rcases List.mem_append.mp ha with low|high
  · exact planeBase_originalZeroCentreThird room a low
  rcases List.mem_cons.mp high with rfl|mem
  · norm_num;linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  have bound : 4*e.1-e.2≤14 := by
    rcases (show e=(7/2,0) ∨ e=(4,2) by simpa using he) with rfl|rfl <;> norm_num
  simp only [Nat.cast_add,Nat.cast_sub room,Nat.cast_ofNat]
  linarith

/-- Add the zero- and nonzero-centre estimates on the very same original
pair grid, for every displacement including a vertex displacement. -/
theorem planeBase_originalNonoppositeRows_of_ratio {H : EtaleData}
    (ratio : Claim.cubicRatio H) (trace : Claim.traceAndWeights H) (betti : Claim.uniformBetti H)
    (eight : PlaneBaseEffectiveNonzeroRows) (n : ℕ) :
    ∃ (p₀ b : ℕ) (A : ℝ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ F : Poly k n,geoForm 3 F → singularCodim F 3 →
      (geomNormal F 4 4 fun M ↦ containsPlane M.base) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
      rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F {x | (hessian F x).rank=8}
        (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) (planeBase_originalNonoppositeTable n) b A := by
  obtain ⟨p,b,C,cp,zero⟩ := planeBase_originalZeroCentreRows_of_ratio ratio trace betti n
  obtain ⟨q,d,D,dp,nonzero⟩ := planeBase_originalNonzeroCentreRows eight n
  refine ⟨max p q,b+d,C+D,add_pos cp dp,?_⟩
  intro k _ _ large F geo cod shape ψ nt
  have left := zero k ((le_max_left ..).trans_lt large) F geo cod shape ψ nt
  have right := nonzero k ((le_max_right ..).trans_lt large) F geo cod shape ψ nt
  have eq (h l : Vec k n) :
      scalarPiece ψ F {x | (hessian F x).rank=8} (fun _ _ b r ↦ b*r*(b+r)≠0) h l =
      scalarPiece ψ F {x | (hessian F x).rank=8}
        (fun h x b r ↦ b*r*(b+r)≠0 ∧ (hessian F (x+(r/(b+r)) • h)).rank≤5) h l +
      scalarPiece ψ F {x | (hessian F x).rank=8}
        (fun h x b r ↦ b*r*(b+r)≠0 ∧ ¬(hessian F (x+(r/(b+r)) • h)).rank≤5) h l := by
    simp only [scalarPiece,phaseSum,←mul_add,←Finset.sum_add_distrib,Set.mem_ofPred_eq]
    apply congrArg _
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases low : (hessian F (x+(r/(b+r)) • h)).rank≤5 <;> simp [low]
  simp_rw [eq]
  exact rows_add cp.le dp.le left right

theorem planeBase_originalNonoppositeRows (eight : PlaneBaseEffectiveNonzeroRows) (n : ℕ) :
    ∃ (p₀ b : ℕ) (A : ℝ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ F : Poly k n,geoForm 3 F → singularCodim F 3 →
      (geomNormal F 4 4 fun M ↦ containsPlane M.base) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
      rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F {x | (hessian F x).rank=8}
        (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) (planeBase_originalNonoppositeTable n) b A :=
  planeBase_originalNonoppositeRows_of_ratio CubicRatio.cubicRatio_proved
    Deligne.referenceEtale_traceAndWeights referenceEtale_uniformBetti eight n

end DimensionGrowth
