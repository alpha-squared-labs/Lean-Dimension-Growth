/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionPlaneOpen
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectivePlaneConductor
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveCoordinateChange
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.AmbientSectionLifting
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.TernaryConic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Nullstellensatz

/-! A fixed finite birational projection with a compatible centre gives
an integral section meeting the prescribed source frame test. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d δ r : ℕ}

omit [CharZero k] in
/-- All four-spaces through this centre are obtained by pulling back target
planes. A frame test met at one four-space is met on an integral section. -/
theorem finiteProjection_inFrameOpen (I : Ideal (Poly k n)) (proj : IsProjectiveIdeal I)
    (degree : DimDegree I d δ) (high : 2≤δ) (M : Matrix (Fin (d+2)) (Fin n) ℤ)
    (finite : Module.Finite (projectionAlgebra I (projectionForms M)) (Poly k n ⧸ I))
    (conductor : ∃ b : projectionAlgebra I (projectionForms M), b ≠ 0 ∧ ∀ x : Poly k n ⧸ I,
      b.val*x ∈ projectionAlgebra I (projectionForms M)) :
    let L := (M.map (Int.castRingHom k)).mulVecLin
    Function.Surjective L ∧ ∀ {r : ℕ}, d+3=n → 3+r=d+2 → ∀ (D : Submodule k (Vec k n)), finrank k D=4 → L.ker≤D →
    ∀ (E : Vec k n →ₗ[k] Vec k n) (F : MvPolynomial (Fin 4 × Fin n) k),
      (∀ U : Vec k 4 →ₗ[k] Vec k n, Function.Injective U → U.range = D →
        eval (secantFrameEntries fun i ↦ E (U (Pi.single i 1))) F ≠ 0) →
      ∃ U : Vec k 4 →ₗ[k] Vec k n, Function.Injective U ∧
        eval (secantFrameEntries fun i ↦ E (U (Pi.single i 1))) F ≠ 0 ∧ (I.map (linearPullback U).toRingHom).radical.IsPrime := by
  let _ : I.IsPrime := proj.2.1
  let L := (M.map (Int.castRingHom k)).mulVecLin
  have geom := conePrime_map_algClosed (algebraMap k (Alg k)) I
  obtain ⟨G,kernel,form⟩ := finiteProjection_equation I proj geom degree M finite conductor
  have image : L '' zeroLocus k I = {y | eval y G=0} := by
    change intMap M '' zeroLocus k I = _
    rw [finiteProjection_image I M finite,kernel,zeroLocus_span]
    ext z; simp [aeval_eq_eval]
  have span := irreducibleHypersurface_span form.1 form.irreducible high
  have onto : Function.Surjective L := LinearMap.range_eq_top.mp (top_unique (by
    rw [← span,← image]
    exact Submodule.span_le.mpr (by rintro _ ⟨x,_,rfl⟩; exact LinearMap.mem_range_self L x)))
  refine ⟨onto,?_⟩
  intro r size dims D rank inside E F start
  have dimL := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dimL
  have sum : d+2+finrank k L.ker=n := dimL
  have one : finrank k L.ker=1 := by omega
  have coords : linearPullback L = aeval (projectionForms (k:=k) M) := by
    ext i : 1
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,eval_X,aeval_X]
    exact (aeval_projectionForms M x i (K:=k)).symm
  let ψ := (Ideal.Quotient.mkₐ k I).comp (linearPullback L)
  have eq : ψ=projectionMap I M := by dsimp only [ψ,projectionMap]; rw [coords]
  have sub : ψ.range = projectionAlgebra I (projectionForms M) := eq ▸ projectionMap_range I M
  obtain ⟨H,proper,integral⟩ := finiteBirational_planeSection L G (eq.symm ▸ kernel) (by change Module.Finite ψ.range _; rw [sub]; exact finite)
    (by change ∃ b : ψ.range, b≠0 ∧ ∀ x : Poly k n ⧸ I, b.val*x∈ψ.range; rw [sub]; exact conductor)
  obtain ⟨e,A,nA,test⟩ := projectionPlane_frameOpen L onto one dims D rank inside E F start
  obtain ⟨W,hw,irr,away⟩ := projectivePlaneBertini_conductorInOpen e G H form.1 form.irreducible high proper A nA
  obtain ⟨U,inj,cart,hit⟩ := test W hw
  have room : ((2+r : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Poly k n ⧸ I) := by
    rw [coneDimension_of_dimDegree I proj degree]
    exact_mod_cast (show 2+r ≤ d+1 by omega)
  exact ⟨U,inj,hit,integral e W irr away room U inj cart⟩

omit [IsAlgClosed k] [CharZero k] in
/-- The ordered images of the coordinate basis span exactly the range. -/
theorem fourFrame_span_range (L : Vec k 4 →ₗ[k] Vec k n) :
    Submodule.span k (Set.range fun i ↦ L (Pi.single i 1)) = L.range := by
  rw [show Set.range (fun i ↦ L (Pi.single i 1)) = L '' Set.range (Pi.basisFun k (Fin 4)) by
    rw [← Set.range_comp]; exact congrArg Set.range (funext fun i ↦ by simp [Pi.basisFun_apply]),← Submodule.map_span,(Pi.basisFun k (Fin 4)).span_eq,Submodule.map_top]

omit [CharZero k] in
/-- Transfer the integral cut from transformed coordinates to any frame
with the same original range. Both radicals use the original defining ideals. -/
theorem integralSection_changeFrame (I : Ideal (Poly k n)) (E : Vec k n ≃ₗ[k] Vec k n)
    (U V : Vec k 4 →ₗ[k] Vec k n) (inj : Function.Injective V)
    (range : (E.toLinearMap.comp U).range = V.range)
    (prime : ((linearChangeIdeal E I).map (linearPullback U).toRingHom).radical.IsPrime) :
    (I.map (linearPullback V).toRingHom).radical.IsPrime := by
  let J := ((linearChangeIdeal E I).map (linearPullback U).toRingHom).radical
  let B := E.toLinearMap.comp U
  let T := B '' zeroLocus k J
  have van : vanishingIdeal k T = J.comap (linearPullback B).toRingHom := by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K:=k) (P:=J)]
    ext f
    constructor
    · exact fun hf x hx ↦ (eval_linearPullback B x f).trans (hf _ ⟨x,hx,rfl⟩)
    · rintro hf _ ⟨x,hx,rfl⟩
      exact (eval_linearPullback B x f).symm.trans (hf x hx)
  apply integralSection_of_ambientIntersection I V inj T (van ▸ prime.comap _)
  intro x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(linearChangeIdeal_points E I (U z)).mp ((SpanningCubicProjection.radicalSection_points U _ _).mp hz),
      range ▸ LinearMap.mem_range_self B z⟩
  · rintro ⟨on,hit⟩
    obtain ⟨z,rfl⟩ := (range.symm ▸ hit : x ∈ B.range)
    exact ⟨z,(SpanningCubicProjection.radicalSection_points U _ _).mpr ((linearChangeIdeal_points E I (U z)).mpr on),rfl⟩

end DimensionGrowth
