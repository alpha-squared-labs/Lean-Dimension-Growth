/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryNonoppositeRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeAllRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPresentation
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.SixConjugateSingleBounds
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointCubicZeroBlock

/-! All scalar pairs in the original masked centered correlation for
the count for a geometric singular plane. The same ground-field open set admits the single-endpoint
bound when supplied by a pair of geometric singular six-planes. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel

def binaryCorrelationTable : List (ℝ × ℕ) := binaryNonoppositeTable++binaryOppositeTable

theorem binaryCorrelationTable_fifth : ∀ a∈binaryCorrelationTable,6*a.1-a.2≤34 := by
  intro a mem
  exact (List.mem_append.mp mem).elim (binaryNonoppositeTable_fifth a) (binaryOppositeTable_fifth a)

/-- The table, its complexity bound, the characteristic threshold and
its multiplicative constant are uniform in both geometric frames. -/
theorem centeredCorrelation_allRows (top : Claim.topDegreeTwists) :
    ∃ (C : ℝ) (B p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (M : SixPolarBinaryModel k) (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))), M.factor≠0 →
      F.IsHomogeneous 3 → geomNormal F 4 6 (fun N ↦ N.genericallyFinite) →
      (∀ a w x,eval (e.symm (a,Fin.append w x)) F=dot a (M.ternary.mapValue x)+M.tailValue w x) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun s : Vec k (10+10) ↦
        correlationFT ψ (centered F {y | M.ternary.mapValue (back (m:=2) (e y).2)≠0})
          (front s) (back s)) binaryCorrelationTable B C := by
  obtain ⟨C,B,p₀,pos,normal⟩ := scalarPiece_nonopposite_allRows top
  obtain ⟨D,opposite⟩ := scalarPiece_opposite_allRows
  refine ⟨C+8,B+D,max 3 p₀,by positivity,?_⟩
  intro k _ _ high M F e active hom model form ψ nt
  have char : 3<ringChar k := lt_of_le_of_lt (le_max_left ..) high
  have odd : ringChar k≠2 := by omega
  have nz (i : ℕ) (pos : 0 < i) (le : i ≤ 3) : (i:k)≠0 := fun z ↦
    (le.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k i).mp z))
  let : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  have add := rows_add pos.le (by norm_num : 0≤(8:ℝ))
    (normal k (lt_of_le_of_lt (le_max_right ..) high) M F e active form ψ nt)
    (opposite k M F e hom model form odd ψ nt)
  convert add using 1
  · exact funext (fun s ↦ centeredCorrelation_scalarSplit ψ nt F _ (front s) (back s))
  · rfl

/-- The actual pair of geometric singular planes selects one derivative
mask independent of the character. Both the single and centered
correlation estimates apply over the given field, also for split pairs. -/
theorem planePair_originalFiniteField (top : Claim.topDegreeTwists) :
    ∃ (C D : ℝ) (B b p₀ : ℕ),0<C ∧ 0<D ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H),
      (endpointNormalForms E indep).genericallyFinite →
      ∀ V : Submodule (Alg k) (Vec (Alg k) 10),(V:Set _)⊆singularCone (geometric E.F) →
      ∀ I J : Submodule k (Vec k 10),baseSpace I=geometricEndpointFreePlane E⊓V →
      baseSpace J=geometricEndpointFreePlane E⊔V → finrank k I=5 → finrank k J=7 →
      ∃ (P : Endpoint k 10 6 4) (u : Fin 5 → Vec k 10),
        P.F=E.F ∧ P.frame=E.frame ∧ P.H=E.H ∧ P.G=E.G ∧
        P.openSet={x | ∃ i,eval x (geometric (polar E.F (u i)))≠0} ∧ complexity P.openSet 10 ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 →
          rows (fun s : Vec k (10+10) ↦ correlationFT ψ (centered P.F {y | geomGrid P.openSet y})
            (front s) (back s)) binaryCorrelationTable B C ∧
          ∃ S : Set (Vec (Alg k) 10),complexity S b ∧ codimAtLeast S 2 ∧
            ∀ l,‖P.original ψ 0 l false‖≤D*residueSize k^7 ∧ (¬geomGrid S l → P.original ψ 0 l false=0) := by
  obtain ⟨C,B,p₀,pc,applyRows⟩ := centeredCorrelation_allRows top
  obtain ⟨D,b,pd,one⟩ := sixQuaternary_nonzeroMask_single 10
  refine ⟨C,D,B,b,max 2 p₀,pc,pd,?_⟩
  intro k _ _ high E indep gen V sing I J core hull ri rj
  have odd : ringChar k≠2 := (lt_of_le_of_lt (le_max_left ..) high).ne'
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨P,e,M,pF,pf,pH,pG,mask,cx,normals,active,form,grid⟩ :=
    sixQuaternary_binaryModelOfPlanePair E indep gen V sing I J core hull ri rj
  refine ⟨P,fun i ↦ e.symm (Pi.single i 1,0),pF,pf,pH,pG,mask,cx,?_⟩
  intro ψ nt
  have hom : P.F.IsHomogeneous 3 := IsHomogeneous.of_map φ.injective (endpoint_geometricHomogeneous P)
  have model : geomNormal P.F 4 6 (fun N ↦ N.genericallyFinite) := pF ▸
    ⟨endpointNormalForms E indep,⟨E.frame.toLinearMap,E.frame.surjective,E.eqn⟩,gen⟩
  have eq : {y | geomGrid P.openSet y}={y | M.ternary.mapValue (back (m:=2) (e y).2)≠0} := Set.ext grid
  refine ⟨eq ▸ applyRows k (lt_of_le_of_lt (le_max_right ..) high) M P.F e active hom model form ψ nt,?_⟩
  exact one k odd P (pH ▸ indep) cx (fun z hz ↦ pH ▸ normals z hz) ψ nt

end DimensionGrowth.SixPolarBinaryModel
