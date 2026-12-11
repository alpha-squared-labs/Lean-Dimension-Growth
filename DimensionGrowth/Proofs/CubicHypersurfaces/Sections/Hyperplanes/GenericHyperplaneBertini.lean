/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.MarkedPencilGeneric
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FiniteFieldBertiniTests
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.OddWeierstrassCount
import DimensionGrowth.Proofs.Algebra.Polynomials.FactorSpecialization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Qualitative Bertini for affine hypersurfaces. Pick a geometric smooth
point of the first generic section and pass a second hyperplane with fresh
independent slopes through that point. Specializing the new slopes to the
old slopes recovers the original parameter embedding. Thus the marked
pencil is a genuine field extension of the original generic section. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k l : Type} [Field k] [Field l] {r : ℕ}

private theorem irreducible_over_algClosedExtension [IsAlgClosed l] (φ : k →+* l) {F : Poly k r}
    (irr : Irreducible (geometric F)) (pos : 1≤F.totalDegree) : Irreducible (map φ F) := by
  obtain ⟨_,test⟩ := affineIrreducibility_tests F F.totalDegree pos
  let j := algebraMap k (Alg k)
  have equal (a : k) : j a=0 ↔ φ a=0 := (map_eq_zero_iff j j.injective).trans (map_eq_zero_iff φ φ.injective).symm
  have degree : (map j F).totalDegree=F.totalDegree := by simp only [totalDegree,support_map_of_injective _ j.injective]
  exact (test (Alg k) l j φ (fun a _ ↦ equal a) degree irr).2

private theorem smoothPoint_of_squarefree [IsAlgClosed k] {G : Poly k r} (sq : Squarefree G)
    (degree : 1≤G.totalDegree) {i : Fin r} (di : pderiv i G ≠0) :
    ∃ p : Vec k r, eval p G=0 ∧ eval p (pderiv i G)≠0 := by
  by_contra! bad
  let I := Ideal.span ({G} : Set (Poly k r))
  have van : pderiv i G ∈ vanishingIdeal k (zeroLocus k I) := fun p hp ↦ bad p (hp G (Ideal.mem_span_singleton_self G))
  have rad : I.IsRadical := isRadical_iff_span_singleton.mp sq.isRadical
  rw [vanishingIdeal_zeroLocus_eq_radical,rad.radical] at van
  have low := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp van) di
  have high := totalDegree_pderiv_le i G
  omega

/-- A second pencil through an incident point has independent parameters
over the *original* ground field. Its slopes can be specialized back to
those of the original pencil. -/
private theorem markedParameterEmbedding {Ω : Type} [Field Ω] {m : ℕ}
    (τ : Poly k (m+1) →+* Ω) (injτ : Function.Injective τ) (a : Vec Ω (m+1))
    (incident : a 0 - ∑ j : Fin m,τ (X j.succ)*a j.succ = τ (X 0)) :
    let S := Poly k (m+1)
    let L := FractionRing S
    let φ := τ.comp (C : k →+* S)
    let U := Poly Ω m
    let E := FractionRing U
    let κ := algebraMap U E
    let ρ := κ.comp (C : Ω →+* U)
    let u := fun j : Fin m ↦ κ (X j)
    let a' := ρ ∘ a
    ∃ η : L →+* E,∀ F : Poly k (m+1),map η (functionFieldHyperplaneSlice F) =
      parallelHyperplaneSlice u (a' 0-∑ j,u j*a' j.succ) (map ρ (map φ F)) := by
  let S := Poly k (m+1)
  let L := FractionRing S
  let φ := τ.comp (C : k →+* S)
  let w (i : Fin m) := τ (X i.succ)
  let U := Poly Ω m
  let E := FractionRing U
  let κ := algebraMap U E
  let ρ := κ.comp (C : Ω →+* U)
  let u (j : Fin m) := κ (X j)
  let a' := ρ ∘ a
  let T : U := C (a 0) - ∑ j : Fin m, X j * C (a j.succ)
  let θ : S →+* U := eval₂Hom ((C : Ω →+* U).comp φ) (Fin.cons T X)
  let ev : U →+* Ω := eval w
  have θC : θ.comp (C : k →+* S) = (C : Ω →+* U).comp φ := RingHom.ext fun c ↦ eval₂Hom_C ..
  have θ0 : θ (X 0)=T := (eval₂Hom_X' ..).trans (Fin.cons_zero ..)
  have θs (j : Fin m) : θ (X j.succ)=X j := (eval₂Hom_X' ..).trans (Fin.cons_succ ..)
  have et : ev T = τ (X 0) := by
    change eval w (C (a 0)-∑ j : Fin m,X j*C (a j.succ)) = τ (X 0)
    simpa only [map_sub,eval_C,map_sum,map_mul,eval_X,w] using incident
  have comp : ev.comp θ = τ := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      change ev (θ (C c)) = _
      rw [show θ (C c)=C (φ c) from DFunLike.congr_fun θC c]
      exact eval_C ..
    · intro j
      cases j using Fin.cases with
      | zero => exact (congrArg ev θ0).trans et
      | succ j => exact (congrArg ev (θs j)).trans (eval_X (f:=w) j)
  have retract (v : S) : ev (θ v)=τ v := DFunLike.congr_fun comp v
  have injθ : Function.Injective θ := fun x y eq ↦ injτ ((retract x).symm.trans ((congrArg ev eq).trans (retract y)))
  let χ := κ.comp θ
  have injχ : Function.Injective χ := (IsFractionRing.injective U E).comp injθ
  let η : L →+* E := IsFractionRing.lift (A:=S) (K:=L) (g:=χ) injχ
  have lift : η.comp (algebraMap S L)=χ := by
    apply RingHom.ext
    intro x
    exact IsFractionRing.lift_algebraMap (A:=S) (K:=L) (g:=χ) injχ x
  have χC : χ.comp (C : k →+* S) = ρ.comp φ := by
    exact RingHom.ext fun c ↦ congrArg κ (DFunLike.congr_fun θC c)
  have χ0 : χ (X 0)=a' 0-∑ j,u j*a' j.succ := by
    change κ (θ (X 0)) = _
    rw [θ0,show T=_ from rfl,map_sub,map_sum]
    exact congrArg (κ (C (a 0))-·) (Finset.sum_congr rfl (fun _ _ ↦ map_mul ..))
  have χs (j : Fin m) : χ (X j.succ)=u j := congrArg κ (θs j)
  refine ⟨η,fun F ↦ ?_⟩
  change map η (map (algebraMap S L) (hyperplaneIncidencePolynomial F)) = _
  rw [map_map,lift,hyperplaneIncidencePolynomial_map,χ0,χC,map_map]
  exact congrArg (fun v ↦ parallelHyperplaneSlice v _ _) (funext χs)

/-- A generic affine hyperplane section of a geometrically integral
hypersurface of dimension at least two is geometrically integral over
the algebraic closure of its parameter function field, in every
characteristic. -/
theorem genericHyperplaneSlice_irreducible {n : ℕ} {F : Poly k (((n+1)+1)+1)}
    (degree : 2≤F.totalDegree) (irr : Irreducible (geometric F)) : Irreducible (genericHyperplaneSlice F) := by
  classical
  let m := (n+1)+1
  let S := Poly k (m+1)
  let L := FractionRing S
  let Ω := Alg L
  let τ := genericHyperplaneMap k m
  let φ := τ.comp (C : k →+* S)
  let t := τ (X 0)
  let w (i : Fin m) := τ (X i.succ)
  let G := genericHyperplaneSlice F
  have injτ : Function.Injective τ := (algebraMap L Ω).injective.comp (IsFractionRing.injective S L)
  have gen : G = parallelHyperplaneSlice w t (map φ F) := rfl
  obtain ⟨i,di⟩ := genericHyperplaneSlice_exists_pderiv irr
  have dg : 1≤G.totalDegree := by rw [show G=genericHyperplaneSlice F from rfl,genericHyperplaneSlice_totalDegree]; omega
  obtain ⟨b,bOn,db⟩ := smoothPoint_of_squarefree (genericHyperplaneSlice_squarefree irr) dg di
  let a : Vec Ω (m+1) := Fin.cons (t+eval b (linForm w)) b
  have on : eval a (map φ F)=0 := by
    change eval (Fin.cons (t+eval b (linForm w)) b) (map φ F)=0
    rw [←parallelHyperplaneSlice_eval,←gen]
    exact bOn
  have smooth : ∃ j,eval a (pderiv j (map φ F))≠0 := by
    by_contra! zero
    apply db
    change eval b (pderiv i G)=0
    rw [gen,parallelHyperplaneSlice_pderiv,map_add,map_mul,parallelHyperplaneSlice_eval,parallelHyperplaneSlice_eval]
    change _ * eval a (pderiv 0 (map φ F)) + eval a (pderiv i.succ (map φ F))=0
    rw [zero,zero,mul_zero,zero_add]
  have irΩ := irreducible_over_algClosedExtension φ irr (by omega)
  have df : (map φ F).totalDegree=F.totalDegree := by simp only [totalDegree,support_map_of_injective _ φ.injective]
  have incident : a 0 - ∑ j : Fin m,τ (X j.succ)*a j.succ = τ (X 0) := by
    change t+eval b (linForm w) - ∑ j,w j*b j = t
    simp only [linForm,map_sum,map_mul,eval_C,eval_X]
    exact add_sub_cancel_right t _
  obtain ⟨η,model⟩ := markedParameterEmbedding τ injτ a incident
  have ir := markedHyperplaneThrough_geometric irΩ (df ▸ degree) a on smooth
  rw [←functionFieldHyperplaneSlice_geometric]
  apply geometric_irreducible_of_fieldExtension η
  rw [model F]
  exact ir

theorem finiteFieldGenericHyperplane_proved (n δ : ℕ) (dim : 1≤n) (degree : 2≤δ) :
    finiteFieldGenericHyperplane n δ := by
  cases n with
  | zero => omega
  | succ n =>
    intro k _ _ F d irr _ _
    exact genericHyperplaneSlice_irreducible (d ▸ degree) irr

/-- The finite-field source in every degree and dimension now requires
only bounds for curves in the plane. -/
theorem finiteFieldHypersurfaceCount_of_plane (hasse : weierstrassTraceBound)
    (curves : ∀ δ : ℕ,4≤δ → finiteFieldCountWithoutCentre 1 δ) : Claim.finiteFieldHypersurfaceCount :=
  finiteFieldHypersurfaceCount_of_planeAndBertini hasse curves (fun n δ d h ↦ finiteFieldGenericHyperplane_proved n δ d (by omega))

/-- Stepanov's odd-characteristic estimate leaves the elliptic input
only in characteristic two; the other input is for plane curves of degree at least four. -/
theorem finiteFieldHypersurfaceCount_of_characteristicTwoAndPlane (hasse : ellipticTraceBoundInCharTwo)
    (curves : ∀ δ : ℕ,4≤δ → finiteFieldCountWithoutCentre 1 δ) : Claim.finiteFieldHypersurfaceCount :=
  finiteFieldHypersurfaceCount_of_planeCubicAndBertini (finiteField_planeCubic_of_characteristicTwo hasse) curves
    (fun n δ d h ↦ finiteFieldGenericHyperplane_proved n δ d (by omega))

/-- The cubic finite-field estimate in every dimension follows from its smooth plane case. -/
theorem finiteFieldCubicCount_of_smoothPlane (plane : finiteFieldSmoothProjectivePlaneCubicCount) (n : ℕ) :
    finiteFieldHypersurfaceCountAt n 3 := by
  induction n with
  | zero => exact finiteFieldZeroDimensional_count 3 (by decide)
  | succ n ih =>
    cases n with
    | zero =>
      change finiteFieldHypersurfaceCountAt 1 3
      simpa only [finiteFieldHypersurfaceCountAt,Nat.cast_one] using
        finiteFieldPlaneCubic_source_of_projectivelySmooth plane
    | succ n =>
      exact finiteFieldCountAt_of_parallelPencils (n+1) 3 (by decide) ih
        (finiteFieldParallelPencils_of_generic (n+1) 3 (by decide) (finiteFieldGenericHyperplane_proved _ _ (by omega) (by decide)))

theorem finiteFieldCubicCount_of_Weierstrass (hasse : weierstrassTraceBound) (n : ℕ) :
    finiteFieldHypersurfaceCountAt n 3 :=
  finiteFieldCubicCount_of_smoothPlane (finiteField_planeCubic_of_Weierstrass hasse) n

theorem projectiveCubicCover_of_Weierstrass (K : Type) [Field K] [NumberField K]
    (hasse : weierstrassTraceBound) (e : ℕ) (dim : 1≤e) : projectiveCoverAt K e 3 :=
  projectiveCoverAt_of_chartCount K e 3 dim (by decide) (finiteFieldCubicCount_of_Weierstrass hasse e)

end DimensionGrowth
