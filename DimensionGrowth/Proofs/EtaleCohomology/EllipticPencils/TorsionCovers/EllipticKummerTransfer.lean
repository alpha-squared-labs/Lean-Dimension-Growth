/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticKummerRelation

/-! Generic-point embeddings and the Frobenius polynomial on actual elliptic points.

The zero-degree subgroup is finite over a finite constant field. If
the characteristic expression at the generic point `η` has order
`n > 0`, its value at `[n]η` is zero. The abscissa of `[n]η` has degree
`n²`, so evaluation there gives an injective field map and the expression
already vanishes at `η`. For an algebraically closed constant extension,
translation by any constant point preserves transcendence of the
abscissa. Evaluating at the two translates recovers the relation on
the constant point group. -/

@[expose] public noncomputable section
open Polynomial WeierstrassCurve IntermediateField
open scoped WeierstrassCurve Classical
open DimensionGrowth.EllipticQuadraticPointCount (curve rhs)
open DimensionGrowth.EllipticKummerDegree (xDegree)
open DimensionGrowth.EllipticKummerGeneric
namespace DimensionGrowth.EllipticKummerTransfer

variable {k : Type} [Field k] {M : Type} [Field M] [Algebra k M]

private def atX (x : M) (trans : Transcendental k x) : F k →ₐ[k] M :=
  (k⟮x⟯).val.comp (RatFunc.algEquivOfTranscendental x trans).toAlgHom

private theorem atX_poly (x : M) (trans : Transcendental k x) (g : k[X]) :
    atX x trans (algebraMap k[X] (F k) g) = g.aeval x := by
  change (↑((RatFunc.algEquivOfTranscendental x trans) (algebraMap k[X] (F k) g)) : M) = _
  rw [RatFunc.algEquivOfTranscendental_algebraMap]
  exact ((k⟮x⟯).aeval_coe (AdjoinSimple.gen k x) g).symm

/-- A point whose x-coordinate is transcendental is an image of the
generic point under a field embedding of the elliptic function field. -/
theorem exists_generic_embedding (a b c : k) [(curve a b c).IsElliptic] [DecidableEq M]
    (P : ((curve a b c)⁄M).toAffine.Point) (trans : Transcendental k (P.xRep 0)) :
    ∃ φ : K (genericCubic a b c) →ₐ[k] M,
      Affine.Point.map (W':=curve a b c) φ (genericPoint a b c).val = P := by
  cases P with
  | zero =>
    exact (trans (show IsAlgebraic k (1:M) from isAlgebraic_one)).elim
  | some x y h =>
    change Transcendental k x at trans
    let D := genericCubic a b c
    let σ := atX x trans
    let _ : Algebra (F k) M := σ.toRingHom.toAlgebra
    have square : y*y=σ D := by
      rw [show σ D = (EllipticHalving.cubic a b c).aeval x from atX_poly x trans _]
      simpa [sq,Polynomial.aeval_def,EllipticHalving.cubic_map_eval,rhs,curve,
        WeierstrassCurve.baseChange,WeierstrassCurve.map] using (Affine.equation_iff x y).mp h.1
    let φ₀ : K D →ₐ[F k] M := QuadraticAlgebra.lift ⟨y,by
      rw [zero_smul,add_zero,Algebra.smul_def,mul_one]
      exact square⟩
    let φ : K D →ₐ[k] M :=
      { φ₀.toRingHom with
        commutes' r := by
          change φ₀ (algebraMap (F k) (K D) (algebraMap k (F k) r)) = _
          rw [φ₀.commutes]
          exact σ.commutes r }
    have xx : φ (algebraMap (F k) (K D) RatFunc.X) = x := by
      change φ₀ (algebraMap (F k) (K D) RatFunc.X) = x
      rw [φ₀.commutes]
      exact RatFunc.algEquivOfTranscendental_X x trans
    have yy : φ QuadraticAlgebra.omega = y := by
      change φ₀ QuadraticAlgebra.omega = y
      simp [φ₀,QuadraticAlgebra.lift]
    refine ⟨φ,?_⟩
    change Affine.Point.some (φ (algebraMap (F k) (K D) RatFunc.X)) (φ QuadraticAlgebra.omega) _ = _
    exact (Affine.Point.some.injEq ..).mpr ⟨xx,yy⟩

section FiniteField
variable [Fintype k]

def characteristic (W : WeierstrassCurve k) (L : Type) [Field L] [Algebra k L] [DecidableEq L] :
    (W⁄L).toAffine.Point →+ (W⁄L).toAffine.Point :=
  let π := Affine.Point.map (W':=W) (FiniteField.frobeniusAlgHom k L)
  let q : ℤ := Fintype.card k
  π.comp π - (q+1-W.pointCount) • π + q • AddMonoidHom.id _

theorem map_frobenius {L : Type} [Field L] [Algebra k L] [DecidableEq L] [DecidableEq M]
    (W : WeierstrassCurve k) (φ : L →ₐ[k] M) (P : (W⁄L).toAffine.Point) :
    Affine.Point.map (W':=W) φ (Affine.Point.map (W':=W) (FiniteField.frobeniusAlgHom k L) P) =
      Affine.Point.map (W':=W) (FiniteField.frobeniusAlgHom k M) (Affine.Point.map (W':=W) φ P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Affine.Point.some (φ (x^Fintype.card k)) (φ (y^Fintype.card k)) _ =
      Affine.Point.some ((φ x)^Fintype.card k) ((φ y)^Fintype.card k) _
    exact (Affine.Point.some.injEq ..).mpr ⟨map_pow ..,map_pow ..⟩

theorem characteristic_natural {L : Type} [Field L] [Algebra k L] [DecidableEq L] [DecidableEq M]
    (W : WeierstrassCurve k) (φ : L →ₐ[k] M) (P : (W⁄L).toAffine.Point) :
    Affine.Point.map (W':=W) φ (characteristic W L P) =
      characteristic W M (Affine.Point.map (W':=W) φ P) := by
  simp only [characteristic,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,
    AddMonoidHom.comp_apply,AddMonoidHom.id_apply,map_add,map_sub,map_zsmul,map_frobenius]

variable (u : F k) [Fact (¬IsSquare u)] [NeZero (2:F k)]

omit [Fintype k] [NeZero (2:F k)] in
private theorem degree_zero (W : WeierstrassCurve k) : degree u W 0=0 := by
  change xDegree (1:F k)=0
  simp [xDegree]

private def degreeZeroGroup (W : WeierstrassCurve k) [W.IsElliptic] : AddSubgroup (antiPoints u W) where
  carrier := {P | degree u W P=0}
  zero_mem' := degree_zero u W
  neg_mem' := fun h ↦ (EllipticKummerGeneric.degree_neg ..).trans h
  add_mem' := fun {P Q} p q ↦ by
    have eq := parallelogram u W P Q
    change degree u W (P+Q)=0
    change degree u W P=0 at p
    change degree u W Q=0 at q
    omega

private theorem degreeZero_finite (W : WeierstrassCurve k) [W.IsElliptic] :
    Finite (degreeZeroGroup u W) := by
  let E := (constantCurve u W).toAffine.Point
  let S : Set E := ⋃ t : k, {P : E | P.xRep 0 = coefficientMap u t}
  have fs : S.Finite := Set.finite_iUnion fun t ↦ Affine.finite_preimage_xRep0 _
  let _ : Finite S := fs.to_subtype
  let f (P : degreeZeroGroup u W) : S := ⟨P.val.val,by
    have z : xDegree (rationalX u W P.val)=0 := P.property
    obtain ⟨c,eq⟩ := (RatFunc.eq_C_iff _).mpr (Nat.max_eq_zero_iff.mp z)
    apply Set.mem_iUnion.mpr
    refine ⟨c,?_⟩
    change P.val.val.xRep 0 = coefficientMap u c
    rw [←rationalX_eq,eq]
    simp [coefficientMap,polynomialMap]⟩
  exact Finite.of_injective f (fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun p : S ↦ (p.val:E)) h)))

omit [Fintype k] in
theorem degree_nsmul (W : WeierstrassCurve k) [W.IsElliptic] (P : antiPoints u W) (n : ℕ) :
    degree u W (n • P) = n^2 * degree u W P := by
  have eq := degree_nsmul_add u W P 0 n
  simp [degree_zero] at eq
  exact_mod_cast eq

/-- The Frobenius polynomial vanishes on the actual generic point,
including its y-coordinate. -/
theorem characteristic_generic (a b c : k) [(curve a b c).IsElliptic] (odd : ringChar k ≠ 2) :
    characteristic (curve a b c) (K (genericCubic a b c)) (genericPoint a b c).val=0 := by
  let D := genericCubic a b c
  let W := curve a b c
  let η := genericPoint a b c
  let π := frobenius D W
  let q : ℤ := Fintype.card k
  let R := π (π η)-(q+1-W.pointCount) • π η+q • η
  have z : degree D W R=0 := EllipticKummerRelation.degree_characteristic D a b c odd η
  let H := degreeZeroGroup D W
  let _ : Finite H := degreeZero_finite D W
  let Z : H := ⟨R,z⟩
  let n := addOrderOf Z
  have hn : 0<n := addOrderOf_pos Z
  have kill : n • R=0 := congrArg Subtype.val (addOrderOf_nsmul_eq_zero Z)
  let P := n • η
  have pos : 0 < xDegree (rationalX D W P) := by
    change 0 < degree D W (n • genericPoint a b c)
    rw [degree_nsmul,degree_generic,Nat.mul_one]
    positivity
  have trans : Transcendental k (P.val.xRep 0) := by
    rw [←rationalX_eq,transcendental_algebraMap_iff (algebraMap (F k) (K D)).injective]
    exact EllipticKummerComposition.transcendental_of_degree_pos pos
  obtain ⟨φ,hφ⟩ := exists_generic_embedding a b c P.val trans
  apply (Affine.Point.map_injective (W':=W) φ)
  calc
    _ = characteristic W (K D) P.val :=
      (characteristic_natural W φ η.val).trans (congrArg (characteristic W (K D)) hφ)
    _ = n • characteristic W (K D) η.val := map_nsmul _ _ _
    _ = 0 := congrArg Subtype.val kill
    _ = _ := rfl

theorem characteristic_at_transcendental [DecidableEq M]
    (a b c : k) [(curve a b c).IsElliptic] (odd : ringChar k ≠ 2)
    (P : ((curve a b c)⁄M).toAffine.Point) (trans : Transcendental k (P.xRep 0)) :
    characteristic (curve a b c) M P=0 := by
  obtain ⟨φ,hφ⟩ := exists_generic_embedding a b c P trans
  have eq := characteristic_natural (curve a b c) φ (genericPoint a b c).val
  exact (congrArg (characteristic (curve a b c) M) hφ.symm).trans
    (eq.symm.trans ((congrArg (Affine.Point.map φ) (characteristic_generic a b c odd)).trans (map_zero _)))

private theorem algebraic_constant {A B : Type} [Field A] [Field B] [Algebra A B] [IsAlgClosed A]
    {x : B} (alg : IsAlgebraic A x) : ∃ z : A, algebraMap A B z=x := by
  have mem := mem_algebraicClosure_iff.mpr alg
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure A B)] at mem
  exact mem

omit [Fintype k] [NeZero (2:F k)] in
theorem xRep_map {L : Type} [Field L] [Algebra k L] [DecidableEq L] [DecidableEq M]
    (W : WeierstrassCurve k) (φ : L →ₐ[k] M) (P : (W⁄L).toAffine.Point) :
    (Affine.Point.map (W':=W) φ P).xRep 0 = φ (P.xRep 0) := by
  cases P with
  | zero => exact (map_one φ).symm
  | some => rfl

omit [Fintype k] [NeZero (2:F k)] in
theorem in_range_of_algebraic [DecidableEq M] [IsAlgClosed M]
    {L : Type} [Field L] [Algebra M L] [Algebra k L] [IsScalarTower k M L] [DecidableEq L]
    (a b c : k) (P : ((curve a b c)⁄L).toAffine.Point) (alg : IsAlgebraic M (P.xRep 0)) :
    P ∈ Set.range (Affine.Point.map (W':=curve a b c) (IsScalarTower.toAlgHom k M L)) := by
  let μ := algebraMap M L
  let φ := IsScalarTower.toAlgHom k M L
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    obtain ⟨x₀,hx⟩ : ∃t : M, μ t=x := algebraic_constant alg
    let f := rhs (algebraMap k M a) (algebraMap k M b) (algebraMap k M c) x₀
    obtain ⟨y₀,hy⟩ := IsAlgClosed.exists_pow_nat_eq f (n:=2) zero_lt_two
    have rhs_eq : μ f = rhs (algebraMap k L a) (algebraMap k L b) (algebraMap k L c) x := by
      simp [f,rhs,μ,←IsScalarTower.algebraMap_apply k M L,←hx]
    have eq : y^2 = μ f := by
      rw [rhs_eq]
      simpa [rhs,curve,WeierstrassCurve.baseChange,WeierstrassCurve.map] using (Affine.equation_iff x y).mp h.1
    have ys : y^2=(μ y₀)^2 := by rw [←map_pow,hy,eq]
    obtain ⟨y₁,hy₁⟩ : ∃t : M, μ t=y := by
      rcases eq_or_eq_neg_of_sq_eq_sq y (μ y₀) ys with yep | yep
      · exact ⟨y₀,yep.symm⟩
      · exact ⟨-y₀,(map_neg μ y₀).trans yep.symm⟩
    have good : ((curve a b c)⁄M).toAffine.Nonsingular x₀ y₁ :=
      ((curve a b c).toAffine.baseChange_nonsingular φ.injective ..).mp
        (show ((curve a b c)⁄L).toAffine.Nonsingular (μ x₀) (μ y₁) by rw [hx,hy₁]; exact h)
    exact ⟨Affine.Point.some x₀ y₁ good,(Affine.Point.some.injEq ..).mpr ⟨hx,hy₁⟩⟩

omit [Fintype k] [NeZero (2:F k)] in
theorem translate_transcendental [DecidableEq M] [IsAlgClosed M]
    {L : Type} [Field L] [Algebra M L] [Algebra k L] [IsScalarTower k M L] [DecidableEq L]
    (a b c : k)
    (η : ((curve a b c)⁄L).toAffine.Point) (tr : Transcendental M (η.xRep 0))
    (T : ((curve a b c)⁄M).toAffine.Point) : Transcendental M
      ((η+Affine.Point.map (W':=curve a b c) (IsScalarTower.toAlgHom k M L) T).xRep 0) := by
  let W := curve a b c
  let φ := IsScalarTower.toAlgHom k M L
  let e := Affine.Point.map (W':=W) φ
  have out : η ∉ Set.range e := by
    rintro ⟨S,rfl⟩
    apply tr
    rw [show (e S).xRep 0=algebraMap M L (S.xRep 0) from xRep_map W φ S]
    exact isAlgebraic_algebraMap _
  intro h
  obtain ⟨S,eq⟩ := in_range_of_algebraic a b c (η+e T) h
  exact out ⟨S-T,by rw [map_sub,eq]; abel⟩

private theorem characteristic_via_extension [DecidableEq M] [IsAlgClosed M]
    {L : Type} [Field L] [Algebra M L] [Algebra k L] [IsScalarTower k M L] [DecidableEq L]
    (a b c : k) [(curve a b c).IsElliptic] (odd : ringChar k ≠ 2)
    (η : ((curve a b c)⁄L).toAffine.Point) (tr : Transcendental M (η.xRep 0))
    (T : ((curve a b c)⁄M).toAffine.Point) : characteristic (curve a b c) M T=0 := by
  let W := curve a b c
  let φ := IsScalarTower.toAlgHom k M L
  let e := Affine.Point.map (W':=W) φ
  have trans := translate_transcendental a b c η tr T
  have first := characteristic_at_transcendental a b c odd η (tr.of_tower_top k)
  have second := characteristic_at_transcendental a b c odd (η+e T) (trans.of_tower_top k)
  rw [map_add,first,zero_add] at second
  apply (Affine.Point.map_injective (W':=W) φ)
  exact (characteristic_natural W φ T).trans (second.trans (map_zero e).symm)

attribute [local instance] Polynomial.algebra

omit [Fintype k] [NeZero (2:F k)] in
theorem exists_transcendental_point (a b c : k) [(curve a b c).IsElliptic] (M : Type) [Field M]
    [Algebra k M] : ∃ P : ((curve a b c)⁄(AlgebraicClosure (RatFunc M))).toAffine.Point,
      Transcendental M (P.xRep 0) := by
  let S := RatFunc M
  let L := AlgebraicClosure S
  let x : L := algebraMap S L RatFunc.X
  have trans : Transcendental M x :=
    (transcendental_algebraMap_iff (algebraMap S L).injective).mpr RatFunc.transcendental_X
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq
    (rhs (algebraMap k L a) (algebraMap k L b) (algebraMap k L c) x) (n:=2) zero_lt_two
  have eq : ((curve a b c)⁄L).toAffine.Equation x y := by
    rw [Affine.equation_iff]
    simpa [rhs,curve,WeierstrassCurve.baseChange,WeierstrassCurve.map] using hy
  let _ : ((curve a b c)⁄L).toAffine.IsElliptic := inferInstanceAs ((curve a b c).map (algebraMap k L)).IsElliptic
  let η := Affine.Point.some x y (Affine.equation_iff_nonsingular.mp eq)
  exact ⟨η,trans⟩

/-- On the geometric point group itself, arithmetic Frobenius satisfies
T²−(q+1−#E(k))T+q. The algebraically closed extension may be arbitrary. -/
theorem characteristic_geometric [DecidableEq M] [IsAlgClosed M]
    (a b c : k) [(curve a b c).IsElliptic] (odd : ringChar k ≠ 2)
    (P : ((curve a b c)⁄M).toAffine.Point) : characteristic (curve a b c) M P=0 := by
  obtain ⟨η,trans⟩ := exists_transcendental_point a b c M
  exact characteristic_via_extension a b c odd η trans P

end FiniteField

end DimensionGrowth.EllipticKummerTransfer
