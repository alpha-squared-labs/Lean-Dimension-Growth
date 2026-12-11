/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNonoppositeRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryFullEndpoints
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernarySquareModel
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLines
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The nonopposite scalar rows for six quaternary quadrics pulled
back from a complete ternary square. The unused normal coordinate adds
one parameter to a fibre and one parameter to the displacement base. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem squareBlockProjection {a b c d : ℕ} (L : Vec k a →ₗ[k] Vec k b)
    (T : Vec k c →ₗ[k] Vec k d) (l : Function.Surjective L) (t : Function.Surjective T) :
    ∃ P : Vec k (a+c) →ₗ[k] Vec k (b+d), Function.Surjective P ∧
      (∀ x,front (n:=d) (P x)=L (front x)) ∧ ∀ x,back (m:=b) (P x)=T (back x) := by
  let P := (splitEndpointCoordinates k b d).symm.toLinearMap.comp
    ((L.prodMap T).comp (splitEndpointCoordinates k a c).toLinearMap)
  have val (x) : P x=Fin.append (L (front x)) (T (back x)) := rfl
  refine ⟨P,?_,fun x ↦ val x ▸ funext (Fin.append_left _ _),fun x ↦ val x ▸ funext (Fin.append_right _ _)⟩
  intro y
  obtain ⟨u,hu⟩ := l (front y)
  obtain ⟨v,hv⟩ := t (back y)
  refine ⟨Fin.append u v,?_⟩
  rw [val,show front (Fin.append u v)=u from funext (Fin.append_left u v),
    show back (Fin.append u v)=v from funext (Fin.append_right u v),hu,hv]
  exact Fin.append_castAdd_natAdd

/-- In ten original displacement and output coordinates, the
three-dimensional two-endpoint stratum costs at least five conditions.
The common projective base is at most one point. Both conclusions hold
over an algebraically closed field of arbitrary characteristic. -/
theorem sixQuaternary_squareEndpoint_codim [IsAlgClosed k] (M : NormalForms k 4 6)
    (L : Vec k 4 →ₗ[k] Vec k 3) (sur : Function.Surjective L)
    (T : Vec k 6 ≃ₗ[k] Vec k 6) (out : ∀ x,T (M.mapValue x)=sixTernarySquare (L x)) :
    M.base.Finite ∧ codimAtLeast (twoEndpointStratum M 3) 5 := by
  let N := squareNormalForms k
  have read (x) : T (M.mapValue x)=N.mapValue (L x) := (out x).trans (funext (square_eval _)).symm
  have dimL := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dimL
  have line : M.base⊆linearPoints L.ker := by
    intro p hp
    change L p.rep=0
    apply (sixTernary_mapValue_zero N _).mp
    rw [←read,show M.mapValue p.rep=0 from hp,map_zero]
  refine ⟨(linearPoints_subsingleton_of_small_rank L.ker (by omega)).finite.subset line,?_⟩
  obtain ⟨Q,ontoQ,headQ,tailQ⟩ := squareBlockProjection L T.toLinearMap sur T.surjective
  obtain ⟨R,ontoR,headR,tailR⟩ := squareBlockProjection L (LinearMap.id (R:=k) (M:=Vec k 2)) sur Function.surjective_id
  have dimR := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ontoR,finrank_top,finrank_fin_fun,finrank_fin_fun] at dimR
  have ker : finrank k R.ker=1 := by omega
  let Z := {z : Vec k (3+6) | 2≤affineDim (fullEndpointFiber N (front z) (back z))}
  have cod : codimAtLeast Z 5 := Or.inr ⟨by decide,affineDim_le_of_dimAtMost (sixTernary_fullEndpoint_high N).2⟩
  have lifts (p : Vec k 4) (v : Vec k 6) :
      twoEndpointFiber M p v ⊆ R ⁻¹' fullEndpointFiber N (L p) (T v) := by
    intro z hz
    change (back (m:=3) (R z) 0)*(back (m:=3) (R z) 1)*(back (m:=3) (R z) 0+back (m:=3) (R z) 1)≠0 ∧
      back (m:=3) (R z) 0 • N.mapValue (front (R z))+back (m:=3) (R z) 1 • N.mapValue (front (R z)+L p)= -(T v)
    simp only [headR,tailR,LinearMap.id_apply,←map_add,←read]
    exact ⟨hz.1,by simpa only [map_add,map_smul,map_neg] using congrArg T hz.2.2.2⟩
  have subset : twoEndpointStratum M 3⊆Q ⁻¹' Z := by
    intro z hz
    change 2≤affineDim (fullEndpointFiber N (front (Q z)) (back (Q z)))
    rw [headQ,tailQ]
    change 2≤affineDim (fullEndpointFiber N (L (front z)) (T (back z)))
    have bound := affineDim_mono (lifts (front z) (back z))
    rw [show affineDim (twoEndpointFiber M (front z) (back z))=3 from hz.2,
      affineDim_surjection_preimage R ontoR,ker,Nat.cast_one] at bound
    by_contra! low
    have one : affineDim (fullEndpointFiber N (L (front z)) (T (back z)))≤1 := ENat.WithBot.lt_add_one_iff.mp low
    exact (by decide : ¬(3:WithBot ℕ∞)≤2) (bound.trans (add_le_add one (le_refl (1:WithBot ℕ∞))))
  rcases codimAtLeast_surjectivePreimage Q ontoQ cod with empty | ⟨cap,bound⟩
  · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ subset))
  exact Or.inr ⟨cap,(affineDim_mono subset).trans bound⟩

/-- All five original-coordinate rows for the nonopposite part of `Claim.descendedSingularPlane`'s
ternary-image case. The residual in the actual residue field is arbitrary. -/
theorem sixQuaternary_squareNonoppositeRows (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) :
    ∃ (C : ℝ) (b p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
        (H : NormalForms k 4 6) (M : NormalForms (Alg k) 4 6)
        (L : Vec (Alg k) 4 →ₗ[Alg k] Vec (Alg k) 3) (T : Vec (Alg k) 6 ≃ₗ[Alg k] Vec (Alg k) 6),
        Function.Surjective L → (∀ x,T (M.mapValue x)=sixTernarySquare (L x)) →
        (∀ i,M.outputs i=geometric (H.outputs i)) →
        (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
        ∀ (ψ : AddChar k ℂ), ψ≠1 → rows (fun s : Vec k (10+10) ↦
          scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) (front s) (back s)) finiteBaseNonoppositeTable b C := by
  obtain ⟨C,b,p₀,pos,apply⟩ := finiteBaseSix_nonoppositeRows_of_codim endpoint top
  refine ⟨C,b,p₀,pos,?_⟩
  intro k _ _ high F e H M L T sur square
  obtain ⟨base,cod⟩ := sixQuaternary_squareEndpoint_codim M L sur T square
  exact apply k high F e H M base cod

end DimensionGrowth
