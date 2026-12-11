/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryCubeOnBase
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilEffectivePresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryProjective
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBasePointCoordinates

/-! The rational flag for the nonzero residual cube in the eight-variable endpoint estimates,
in the original number-field coordinates. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem standardSquare_geometricRank (k : Type) [Field k] :
    ternaryProjectionRank 1 (ternarySquareCentreNormalForms k).geometricModel := by
  let M := (ternarySquareCentreNormalForms k).geometricModel
  let u : Vec (Alg k) 3 := ![0,0,1]
  have base : M.mapValue u = 0 := by
    funext i
    fin_cases i <;> simp [M, u, NormalForms.mapValue, NormalForms.geometricModel,
      ternarySquareCentreNormalForms, squareNormalForms, omitLastSquare, sixTernarySquare, geometric]
  obtain ⟨L,c,onto,nc,ker,read⟩ := fiveTernary_projectionCentre M
  have sq : sixTernarySquare u ≠ 0 := by
    intro h
    have eq := congrFun h 5
    simp [sixTernarySquare,u] at eq
  have line : (Alg k) ∙ sixTernarySquare u = L.ker := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ((read u).trans base))
    (by rw [ker,finrank_span_singleton nc,finrank_span_singleton sq])
  refine ⟨L,sixTernarySquare u,onto,line.symm,read,?_⟩
  rw [sixTernarySymmetric_square]
  have lower : (vecMulVec u u).rank ≠ 0 := by
    intro zero
    have bot := Submodule.finrank_eq_zero.mp ((vecMulVec u u).finrank_span_range_row.trans zero)
    have mem : (vecMulVec u u).row 2 ∈ Submodule.span (Alg k) (Set.range (vecMulVec u u).row) :=
      Submodule.subset_span (Set.mem_range_self _)
    rw [bot] at mem
    have h := congrFun (show (vecMulVec u u).row 2 = 0 from mem) 2
    simp [Matrix.row,vecMulVec,u] at h
  exact le_antisymm (rank_vecMulVec_le ..) (Nat.one_le_iff_ne_zero.mpr lower)

/-- The actual cubic, including its original vertex coordinates, has a
surjective ground-field frame with nonzero residual coefficient. -/
theorem fiveTernary_nonpureSquare_groundFrame {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (geo : geoForm 3 F) (rank : effective F = 8)
    (model : geomNormal F 3 5 (ternaryProjectionRank 1))
    (nonpure : ¬ geomNormal F 3 5 ternarySquareBaseZero) :
    ∃ (L : Vec k n →ₗ[k] Vec k 5 × Vec k 3) (κ : k), Function.Surjective L ∧ κ ≠ 0 ∧
      ∀ x, eval x F = dot (L x).1 (ternarySquareCentreMap (L x).2) + κ * ((L x).2 2)^3 := by
  obtain ⟨G,Q,onto,_,eq⟩ := effective_presentation_with_kernel F rank
  have values (x) : eval x F = eval (Q x) G := eq ▸ eval_linearPullback Q x G
  have geoG := surjectiveQuotient_geoForm Q onto geo values
  let T := (Q.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have lifted : geometric F = linearPullback T (geometric G) := eq ▸ linearPullback_baseChange _ Q G
  have full : effective (geometric G) = 8 :=
    (effective_baseChange G).trans ((surjectiveQuotient_effective Q onto values).symm.trans rank)
  obtain ⟨M,present,one⟩ := model
  have size : finrank (Alg k) (Vec (Alg k) 5 × Vec (Alg k) 3) = 8 := by simp [finrank_prod]
  have member : M.hasModel (geometric G) := (presents_effectiveQuotient_iff size T
    (geometricQuotient_surjective Q onto) (fun x ↦ lifted ▸ eval_linearPullback T x _) full _).mp present
  obtain ⟨E,κ,frame⟩ := fiveTernary_rankOne_polynomialFrame G geoG.1 ⟨M,member,one⟩
  let L := E.toLinearMap.comp Q
  have sur : Function.Surjective L := E.surjective.comp onto
  have form (x) : eval x F = dot (L x).1 (ternarySquareCentreMap (L x).2) + κ * ((L x).2 2)^3 := by
    simpa [L] using (values x).trans (by simpa using frame (E (Q x)).1 (E (Q x)).2)
  refine ⟨L,κ,sur,?_,form⟩
  intro zero
  let N := ternarySquareCentreNormalForms k
  have pure : N.hasModel F := by
    refine ⟨L,sur,fun x ↦ ?_⟩
    change eval x F = dot (L x).1 ((ternarySquareCentreNormalForms k).mapValue (L x).2) + eval (L x).2 0
    rw [form,zero,zero_mul,ternarySquareCentreNormalForms_value,map_zero]
  apply nonpure
  exact (fiveTernary_pureSquare_iff_baseZero F).mp
    ⟨N.geometricModel,N.geometricModel_hasModel pure,standardSquare_geometricRank k,by simp [N,NormalForms.geometricModel,ternarySquareCentreNormalForms,geometric]⟩

/-- The inverse image of the common zero line has codimension two over
the original field. On it the original cubic is a nonzero cube of a
surjective linear coordinate, even when the presentation has a vertex. -/
theorem fiveTernary_nonpureSquare_axis {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (geo : geoForm 3 F) (rank : effective F = 8)
    (model : geomNormal F 3 5 (ternaryProjectionRank 1))
    (nonpure : ¬ geomNormal F 3 5 ternarySquareBaseZero) :
    ∃ (S : Submodule k (Vec k n)) (z : Vec k n →ₗ[k] k) (κ : k),
      finrank k S + 2 = n ∧ κ ≠ 0 ∧ (∃ x ∈ S, z x = 1) ∧
      ∀ x ∈ S, eval x F = κ * (z x)^3 := by
  obtain ⟨L,κ,onto,nonzero,form⟩ := fiveTernary_nonpureSquare_groundFrame geo rank model nonpure
  let T := (LinearMap.snd k (Vec k 5) (Vec k 3)).comp L
  let q := LinearMap.pi ![(LinearMap.proj (0 : Fin 3)).comp T, (LinearMap.proj (1 : Fin 3)).comp T]
  have sur : Function.Surjective q := by
    intro b
    obtain ⟨x,hx⟩ := onto (0, ![b 0,b 1,0])
    refine ⟨x,?_⟩
    funext i
    fin_cases i <;> simp [q,T,hx]
  have dim := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  let z := (LinearMap.proj (2 : Fin 3)).comp T
  refine ⟨q.ker,z,κ,by omega,nonzero,?_,?_⟩
  · obtain ⟨x,hx⟩ := onto (0, ![0,0,1])
    refine ⟨x,LinearMap.mem_ker.mpr ?_,?_⟩
    · funext i
      fin_cases i <;> simp [q,T,hx]
    · simp [z,T,hx]
  · intro x hx
    have first : (L x).2 0 = 0 := congrFun (LinearMap.mem_ker.mp hx) 0
    have second : (L x).2 1 = 0 := congrFun (LinearMap.mem_ker.mp hx) 1
    have van : ternarySquareCentreMap (L x).2 = 0 := by
      funext i
      fin_cases i <;> simp [ternarySquareCentreMap,first,second]
    rw [form,van]
    simp [dot,z,T]

end DimensionGrowth
