/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryExceptionalCut
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeConormalRank
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-! Four linearly independent ternary quadrics have a rank-three
Jacobian off their common zeros. The affine map has finite fibres on
the complement of the quadratic cut for the projective fibres. In
characteristic zero the resulting three independent output functions
have independent differentials at the generic point. -/

public noncomputable section
open Module Matrix MvPolynomial KaehlerDifferential
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

private theorem quadraticFibre_on_line_finite {Q : Poly k n} (hom : Q.IsHomogeneous 2)
    (v : k) (nv : v≠0) (u : Vec k n) : {x∈k ∙ u | eval x Q=v}.Finite := by
  classical
  let S := {x∈k ∙ u | eval x Q=v}
  rcases S.eq_empty_or_nonempty with zero | ⟨w,hw⟩
  · change S.Finite
    rw [zero]
    exact Set.finite_empty
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hw.1
  have base : b^2*eval u Q=v := (hom.eval_smul b u).symm.trans (hb ▸ hw.2)
  have active : eval u Q≠0 := fun h ↦ nv (by simpa [h] using base.symm)
  apply ((Set.finite_singleton (-w)).insert w).subset
  intro x hx
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hx.1
  have level : a^2*eval u Q=v := (hom.eval_smul a u).symm.trans (ha ▸ hx.2)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ active (level.trans base.symm)) with eq | eq
  · exact Or.inl (ha.symm.trans (eq ▸ hb))
  · exact Or.inr (by rw [←ha,eq,neg_smul,hb]; rfl)

private theorem fourTernary_affineFibres (Q : Fin 4 → Poly k 3) (hom : ∀ i,(Q i).IsHomogeneous 2)
    (ind : LinearIndependent k Q) : ∃ P : Poly k 3, P≠0 ∧ ∀ y : Vec k 4,
      {x : Vec k 3 | eval x P≠0 ∧ ∀ i,eval x (Q i)=y i}.Finite := by
  classical
  obtain ⟨P,np,hP,_,base,regular⟩ := fourTernary_regularFibres_offQuadric Q hom ind
  refine ⟨P,np,?_⟩
  intro y
  by_cases ny : y=0
  · subst y
    exact Set.finite_empty.subset (fun x hx ↦ (hx.1 (base x hx.2)).elim)
  obtain ⟨j,nj⟩ := Function.ne_iff.mp ny
  change y j≠0 at nj
  let p := Projectivization.mk k y ny
  obtain ⟨c,rep⟩ := Projectivization.exists_smul_eq_mk_rep k y ny
  change (c:k) • y=p.rep at rep
  let D := ternaryOutputFibre Q p \ hypersurface P
  have fD : D.Finite := (regular p).1
  let : Finite D := fD.to_subtype
  apply (Set.finite_iUnion (fun t : D ↦ quadraticFibre_on_line_finite (hom j) (y j) nj t.val.rep)).subset
  intro x hx
  have nx : x≠0 := by
    rintro rfl
    exact hx.1 (by simpa using hP.eval_smul (0:k) (0 : Vec k 3))
  let t := Projectivization.mk k x nx
  obtain ⟨s,st⟩ := Projectivization.exists_smul_eq_mk_rep k x nx
  change (s:k) • x=t.rep at st
  have member : t∈D := by
    refine ⟨⟨(s:k)^2/(c:k),div_ne_zero (pow_ne_zero _ s.ne_zero) c.ne_zero,?_⟩,?_⟩
    · funext i
      rw [←st,←rep,(hom i).eval_smul,hx.2 i,smul_smul,div_mul_cancel₀ _ c.ne_zero]
      rfl
    · change eval t.rep P≠0
      rw [←st,hP.eval_smul]
      exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hx.1
  exact Set.mem_iUnion.mpr ⟨⟨t,member⟩,Submodule.mem_span_singleton.mpr
    ⟨(s:k)⁻¹,by rw [←st,inv_smul_smul₀ s.ne_zero]⟩,hx.2 j⟩

/-- A polynomial map with finite fibres on a nonempty principal open
of affine space has a full-rank Jacobian somewhere on the complement
of any prescribed nonzero polynomial. -/
theorem finiteOpenFibres_fullJacobian [IsAlgClosed k] [CharZero k] (Q : Fin m → Poly k n)
    (P : Poly k n) (np : P≠0) (fib : ∀ y : Vec k m,{x : Vec k n | eval x P≠0 ∧ ∀ i,eval x (Q i)=y i}.Finite)
    (B : Poly k n) (nb : B≠0) : ∃ x : Vec k n, eval x B≠0 ∧ n≤(jacobian Q x).rank := by
  classical
  let U : Chart k n := ⟨[],[P]⟩
  have carrier (x : Vec k n) : x∈U.carrier ↔ eval x P≠0 := by simp [U,Chart.carrier]
  have dense : vanishingIdeal k U.carrier=⊥ := bot_unique (vanishingIdeal_le_prime_of_open ⊥
    (by infer_instance) P np U.carrier (fun x _ hx ↦ (carrier x).mpr hx))
  obtain ⟨s,bd⟩ := U.exists_bound
  have dimU : affineDim U.carrier=n := by
    rw [affineDim,dense,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin]
  have dim := constructible_fibre_dimension (e:=0) U.carrier ⟨_,Chart.complexity_carrier bd⟩ Q
    (fun y ↦ dimAtMost_zero_of_finite ((fib y).subset (fun x hx ↦ ⟨(carrier x).mp hx.1,hx.2⟩)))
  rw [dimU,Nat.cast_zero,add_zero] at dim
  let L := FractionRing (Poly k n)
  let φ := IsScalarTower.toAlgHom k (Poly k n) L
  let g (i : Fin m) := φ (Q i)
  let x (i : Fin n) := φ (X i)
  have ev : aeval x=φ := by ext; simp [x]
  let J := RingHom.ker (aeval (R:=k) g).toRingHom
  let : J.IsPrime := RingHom.ker_isPrime _
  obtain ⟨d,a,dimension,ind⟩ := independent_projective_coordinates J
  have inc : J≤vanishingIdeal k ((fun z i ↦ eval z (Q i)) '' U.carrier) := by
    rintro f hf _ ⟨z,_,rfl⟩
    have comp : φ.comp (aeval Q)=aeval g := by ext; simp [g]
    have van : aeval Q f=0 := (IsFractionRing.injective (Poly k n) L) (by change φ (aeval Q f)=φ 0; rw [map_zero]; exact (DFunLike.congr_fun comp f).trans hf)
    change aeval (R:=k) (fun i ↦ aeval (R:=k) z (Q i)) f=0
    rw [←comp_aeval_apply,van,map_zero]
  have full : n≤d := by exact_mod_cast dim.trans ((ringKrullDim_le_of_surjective (Ideal.Quotient.factor inc)
    (Ideal.Quotient.factor_surjective _)).trans dimension.le)
  let ι := Ideal.kerLiftAlg (aeval (R:=k) g)
  have algInd : AlgebraicIndependent k (fun i ↦ g (a i)) := by
    have eq : (ι ∘ fun i ↦ Ideal.Quotient.mkₐ k J (X (a i)))=fun i ↦ g (a i) :=
      funext (fun i ↦ aeval_X g (a i))
    exact eq ▸ ind.map' (f:=ι) (Ideal.kerLiftAlg_injective _)
  let M : Matrix (Fin m) (Fin n) (Poly k n) := fun i j ↦ pderiv j (Q i)
  let H := M.map φ.toRingHom
  let T := Fintype.linearCombination L fun j ↦ D k L (x j)
  have rows : LinearIndependent L (fun i ↦ H.row (a i)) := by
    apply LinearIndependent.of_comp T
    have eq : T ∘ (fun i ↦ H.row (a i))=fun i ↦ D k L (g (a i)) := by
      funext i
      change (∑ j, φ (pderiv j (Q (a i))) • D k L (x j))=D k L (φ (Q (a i)))
      rw [←ev,←differential_aeval_coordinates]
    exact eq ▸ independentCoordinate_differentials algInd
  have le := Submodule.finrank_mono (Submodule.span_mono (R:=L) (show Set.range (fun i ↦ H.row (a i))⊆Set.range H.row from
    fun _ ⟨i,eq⟩ ↦ ⟨a i,eq⟩))
  rw [finrank_span_eq_card rows,Fintype.card_fin,H.finrank_span_range_row] at le
  obtain ⟨r,c,nonzero⟩ := (flagFrame_rank_iff_minor H n).mp (full.trans le)
  let minor := (M.submatrix r c).det
  have nm : minor≠0 := fun z ↦ nonzero (by rw [show H=M.map φ.toRingHom from rfl,←φ.toRingHom.map_det_submatrix,show (M.submatrix r c).det=0 from z,map_zero])
  obtain ⟨y,valid⟩ : ∃ y : Vec k n, eval y (B*minor)≠0 := by
    by_contra! zero
    exact mul_ne_zero nb nm (MvPolynomial.funext fun y ↦ by simpa using zero y)
  rw [map_mul] at valid
  refine ⟨y,left_ne_zero_of_mul valid,(flagFrame_rank_iff_minor _ _).mpr ⟨r,c,?_⟩⟩
  have atY := right_ne_zero_of_mul valid
  rwa [show minor=(M.submatrix r c).det from rfl,(eval y).map_det_submatrix] at atY

/-- The three normal directions can be tested at a point where a
specified member of the four output coordinates is nonzero. -/
theorem fourTernary_fullJacobian [IsAlgClosed k] [CharZero k] (Q : Fin 4 → Poly k 3)
    (hom : ∀ i,(Q i).IsHomogeneous 2) (ind : LinearIndependent k Q) (j : Fin 4) :
    ∃ z,eval z (Q j)≠0 ∧ 3≤(jacobian Q z).rank := by
  obtain ⟨P,np,fib⟩ := fourTernary_affineFibres Q hom ind
  exact finiteOpenFibres_fullJacobian Q P np fib (Q j) (ind.ne_zero j)

end DimensionGrowth
