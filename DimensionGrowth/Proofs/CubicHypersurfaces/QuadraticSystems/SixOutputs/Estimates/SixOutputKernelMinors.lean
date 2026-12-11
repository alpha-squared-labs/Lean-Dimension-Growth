/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SevenOutputs.SevenOutputNonzeroCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels

/-! Six quadrics obtained by projecting the seven quadrics through a
line. Each nonzero fibre has at most two sign orbits unless every
minor of the two-by-four kernel matrix vanishes. A genuine single
base line then forces the surviving kernel to be purely mixed. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth.BaseLineSix
variable {k : Type} [Field k]

def up (z : Vec k 7) : Vec k 4 := ![z 0,z 1,z 3,z 4]
def down (z : Vec k 7) : Vec k 4 := ![z 1,z 2,z 5,z 6]

def minor (z : Vec k 7) (i j : Fin 4) : k := up z i*down z j-up z j*down z i

theorem minor_value (x : Vec k 4) (i j : Fin 4) : minor (baseLineQuadraticValue x) i j=0 := by
  have u (i : Fin 4) : up (baseLineQuadraticValue x) i=x 0*x i := by fin_cases i <;> simp [up,baseLineQuadraticValue,pow_two]
  have d (i : Fin 4) : down (baseLineQuadraticValue x) i=x 1*x i := by
    fin_cases i <;> simp [down,baseLineQuadraticValue,pow_two];ring
  rw [minor,u,u,d,d];ring

private theorem expand (z D : Vec k 7) (t : k) (i j : Fin 4) :
    minor (z+t • D) i j=minor z i j+t*(up z i*down D j+up D i*down z j-up z j*down D i-up D j*down z i)+t^2*minor D i j := by
  have u (a : Fin 4) : up (z+t • D) a=up z a+t*up D a := by fin_cases a <;> rfl
  have d (a : Fin 4) : down (z+t • D) a=down z a+t*down D a := by fin_cases a <;> rfl
  simp only [minor,u,d];ring

/-- Two distinct sign orbits exhaust any nonzero projected fibre if a
kernel minor is nonzero. The statement applies over arbitrary fields. -/
theorem fourCover (A : Vec k 7 →ₗ[k] Vec k 6) (D : Vec k 7) (ker : A.ker=k ∙ D)
    (i j : Fin 4) (rank : minor D i j≠0) (p : Vec k 4) (level : A (baseLineQuadraticValue p)≠0) :
    ∃ q : Vec k 4,∀ x : Vec k 4,A (baseLineQuadraticValue x)=A (baseLineQuadraticValue p) →
      x=p ∨ x= -p ∨ x=q ∨ x= -q := by
  let Q := baseLineQuadraticValue (k:=k)
  let z := Q p
  have off (x : Vec k 4) (eq : A (Q x)=A z) : x 0≠0 ∨ x 1≠0 := by
    by_contra! zero
    exact level (eq.symm.trans ((congrArg A ((baseLineQuadraticValue_zero x).mpr zero)).trans A.map_zero))
  have param (x : Vec k 4) (eq : A (Q x)=A z) : ∃ t : k,Q x=z+t • D := by
    have mem : Q x-z∈A.ker := by change A (Q x-z)=0;rw [map_sub,eq,sub_self]
    rw [ker] at mem
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp mem
    exact ⟨t,by rw [ht];abel⟩
  let B := up z i*down D j+up D i*down z j-up z j*down D i-up D j*down z i
  have roots (x : Vec k 4) (t : k) (eq : Q x=z+t • D) : t*(B+t*minor D i j)=0 := by
    have val := minor_value x i j
    change minor (Q x) i j=0 at val
    rw [eq,expand,show minor z i j=0 from minor_value p i j] at val
    dsimp only [B];linear_combination val
  by_cases second : ∃ q : Vec k 4,A (Q q)=A z ∧ Q q≠z
  swap
  · refine ⟨p,fun x hx ↦ ?_⟩
    have eq : Q x=z := by_contra fun neq ↦ second ⟨x,hx,neq⟩
    exact ((baseLineQuadraticValue_eq_iff p x (off p rfl)).mp eq).imp_right Or.inl
  obtain ⟨q,hq,diff⟩ := second
  obtain ⟨u,hu⟩ := param q hq
  have nu : u≠0 := fun eq ↦ diff (by simpa [eq] using hu)
  have base := (mul_eq_zero.mp (roots q u hu)).resolve_left nu
  refine ⟨q,fun x hx ↦ ?_⟩
  obtain ⟨t,ht⟩ := param x hx
  rcases mul_eq_zero.mp (roots x t ht) with zero | same
  · have eq : Q x=z := by simpa [zero] using ht
    exact ((baseLineQuadraticValue_eq_iff p x (off p rfl)).mp eq).imp_right Or.inl
  have eqt := mul_right_cancel₀ rank (add_left_cancel (same.trans base.symm))
  exact Or.inr (Or.inr ((baseLineQuadraticValue_eq_iff q x (off q hq)).mp
    (ht.trans (eqt ▸ hu.symm))))

/-- The unresolved direction has zero square block and singular mixed
matrix. With a nonzero kernel generator that mixed matrix has rank one. -/
theorem pureMixed_of_minors {f : ℕ} (A : Vec k 7 →ₗ[k] Vec k f) (D : Vec k 7) (kernel : A D=0)
    (base : ∀ x,A (baseLineQuadraticValue x)=0 → x 0=0 ∧ x 1=0)
    (small : ∀ i j,minor D i j=0) :
    D 0=0 ∧ D 1=0 ∧ D 2=0 ∧ D 3*D 6=D 4*D 5 := by
  have e01 : D 0*D 2-D 1*D 1=0 := small 0 1
  have e02 : D 0*D 5-D 3*D 1=0 := small 0 2
  have e03 : D 0*D 6-D 4*D 1=0 := small 0 3
  have e12 : D 1*D 5-D 3*D 2=0 := small 1 2
  have e13 : D 1*D 6-D 4*D 2=0 := small 1 3
  have lift₁ : baseLineQuadraticValue (up D)=D 0 • D := by
    funext i;fin_cases i <;> simp [baseLineQuadraticValue,up,pow_two] <;>
      solve | ring | linear_combination -e01 | linear_combination -e02 | linear_combination -e03
  have lift₂ : baseLineQuadraticValue (down D)=D 2 • D := by
    funext i;fin_cases i <;> simp [baseLineQuadraticValue,down,pow_two] <;>
      solve | ring | linear_combination -e01 | linear_combination e12 | linear_combination e13
  have h₀ := (base (up D) (by rw [lift₁,map_smul,kernel,smul_zero])).1
  have h₂ := (base (down D) (by rw [lift₂,map_smul,kernel,smul_zero])).2
  change D 0=0 at h₀
  change D 2=0 at h₂
  rw [h₀,zero_mul,zero_sub,neg_eq_zero,mul_self_eq_zero] at e01
  exact ⟨h₀,e01,h₂,sub_eq_zero.mp (small 2 3)⟩

/-- Three distinct sign orbits in one nonzero fibre force the precise
pure mixed exception when the complete-system base is the given plane. -/
theorem pureMixed_of_three (A : Vec k 7 →ₗ[k] Vec k 6) (D : Vec k 7) (ker : A.ker=k ∙ D)
    (base : ∀ x,A (baseLineQuadraticValue x)=0 → x 0=0 ∧ x 1=0)
    (p q r : Vec k 4) (ny : A (baseLineQuadraticValue p)≠0)
    (hq : A (baseLineQuadraticValue q)=A (baseLineQuadraticValue p))
    (hr : A (baseLineQuadraticValue r)=A (baseLineQuadraticValue p))
    (pq : q≠p ∧ q≠ -p) (pr : r≠p ∧ r≠ -p) (qr : r≠q ∧ r≠ -q) :
    D 0=0 ∧ D 1=0 ∧ D 2=0 ∧ D 3*D 6=D 4*D 5 := by
  have kd : D∈A.ker := ker ▸ Submodule.mem_span_singleton_self D
  apply pureMixed_of_minors A D kd base
  intro i j
  by_contra rank
  obtain ⟨w,cover⟩ := fourCover A D ker i j rank p ny
  have qsign := ((cover q hq).resolve_left pq.1).resolve_left pq.2
  have rsign := ((cover r hr).resolve_left pr.1).resolve_left pr.2
  rcases qsign with l|l <;> rcases rsign with m|m
  · exact qr.1 (m.trans l.symm)
  · exact qr.2 (m.trans (congrArg Neg.neg l).symm)
  · exact qr.2 (by rw [m,l,neg_neg])
  · exact qr.1 (m.trans l.symm)

/-- The actual nonzero output level is finite directly from a nonzero
kernel minor, independently of the ground-field cardinality. -/
theorem nonzeroLevels_finite (M : NormalForms k 4 6)
    (e : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6) (D : Vec k 7)
    (ker : A.ker=k ∙ D) (output : ∀ x,M.mapValue (e x)=A (baseLineQuadraticValue x))
    (rank : ∃ i j,minor D i j≠0) (y : Vec k 6) (ny : y≠0) : (M.fiber y).Finite := by
  obtain ⟨i,j,r⟩ := rank
  rcases (M.fiber y).eq_empty_or_nonempty with void | ⟨w,hw⟩
  · rw [void];exact Set.finite_empty
  obtain ⟨b,rfl⟩ := e.surjective w
  have atB : A (baseLineQuadraticValue b)=y := (output b).symm.trans hw
  obtain ⟨a,cover⟩ := fourCover A D ker i j r b (atB ▸ ny)
  apply (Set.toFinite ({e b,e (-b),e a,e (-a)} : Set (Vec k 4))).subset
  intro x hx
  obtain ⟨d,rfl⟩ := e.surjective x
  rcases cover d ((output d).symm.trans ((show M.mapValue (e d)=y from hx).trans atB.symm)) with h | h | h | h <;>
    simp [h]

/-- Applied before counting the two scalar parameters, the finite-fibre
criterion bounds the entire nonzero-centre incidence by dimension two. -/
theorem nonzeroCentre_dimension [IsAlgClosed k] (M : NormalForms k 4 6)
    (e : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6) (D : Vec k 7)
    (ker : A.ker=k ∙ D) (output : ∀ x,M.mapValue (e x)=A (baseLineQuadraticValue x))
    (rank : ∃ i j,minor D i j≠0) (p : Vec k 4) (v : Vec k 6) :
    dimAtMost (nonzeroCentreEndpointFiber M p v) 2 := by
  exact nonzeroCentre_dimension_of_levels M 0 (fun y hy ↦ dimAtMost_zero_of_finite
    (nonzeroLevels_finite M e A D ker output rank y hy)) p v

/-- Adapted coordinates for a system with exactly one projective base line.
The projected seven products have no zero off the standard base plane. -/
theorem singleLine_quotientFrame [IsAlgClosed k] {f : ℕ} (M : NormalForms k 4 f) (line : singleLine M.base) :
    ∃ (e : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k f),
      Function.Surjective A ∧ finrank k A.ker+f=7 ∧
      (∀ x,M.mapValue (e x)=A (baseLineQuadraticValue x)) ∧
      (∀ x,A (baseLineQuadraticValue x)=0 → x 0=0 ∧ x 1=0) := by
  obtain ⟨J,rank,zeros⟩ := normalForms_singleLine_zeroFiber M line
  have base : linearPoints J⊆M.base := fun p hp ↦ (show p.rep∈M.fiber 0 from zeros ▸ hp)
  let grid := (Finset.range 3).map (Infinite.natEmbedding k)
  obtain ⟨e,A,onto,rankKer,plane,output⟩ := quaternary_baseLine_quotient_of_grid grid (by simp [grid]) M J rank base
  let L := e.toLinearMap.comp (baseLineCoordinates k)
  have inj : Function.Injective L := by
    intro z w eq
    have eq' : baseLineCoordinates k z=baseLineCoordinates k w := e.injective eq
    funext i;fin_cases i
    · exact congrFun eq' 2
    · exact congrFun eq' 3
  have dim : finrank k (LinearMap.range L)=2 := (LinearEquiv.ofInjective L inj).finrank_eq.symm.trans (finrank_fin_fun ..)
  have cover : LinearMap.range L=J := Submodule.eq_of_le_of_finrank_le
    (by rintro _ ⟨z,rfl⟩;exact plane z) (rank.trans dim.symm).le
  refine ⟨e,A,onto,rankKer,output,fun x zero ↦ ?_⟩
  have zx : e x∈M.fiber 0 := (output x).trans zero
  have ex : e x∈LinearMap.range L := cover.symm ▸ ((Set.ext_iff.mp zeros (e x)).mp zx)
  obtain ⟨z,hz⟩ := ex
  have eq : x=baseLineCoordinates k z := (e.injective hz).symm
  rw [eq];exact ⟨rfl,rfl⟩

/-- Starting only from the single projective base line one can select
the six-output quotient, with no extra zero off the standard plane.
In this frame a positive-dimensional nonzero-centre exception requires
the nonzero kernel generator to be pure mixed of rank one. -/
theorem singleLine_dichotomy [IsAlgClosed k] (M : NormalForms k 4 6) (line : singleLine M.base) :
    ∃ (e : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6) (D : Vec k 7),
      Function.Surjective A ∧ D≠0 ∧ A.ker=k ∙ D ∧
      (∀ x,M.mapValue (e x)=A (baseLineQuadraticValue x)) ∧
      (∀ x,A (baseLineQuadraticValue x)=0 → x 0=0 ∧ x 1=0) ∧
      ((D 0=0 ∧ D 1=0 ∧ D 2=0 ∧ D 3*D 6=D 4*D 5) ∨
        (∀ y≠0,(M.fiber y).Finite) ∧
        ∀ p v,dimAtMost (nonzeroCentreEndpointFiber M p v) 2) := by
  obtain ⟨e,A,onto,rankKer,output,strict⟩ := singleLine_quotientFrame M line
  have one : finrank k A.ker=1 := by omega
  obtain ⟨d,non,spans⟩ := finrank_eq_one_iff'.mp one
  let D := d.val
  have nd : D≠0 := fun z ↦ non (Subtype.ext z)
  have ker : A.ker=k ∙ D := by
    apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem _ _).2 d.property)
    intro w hw
    obtain ⟨a,eq⟩ := spans ⟨w,hw⟩
    exact Submodule.mem_span_singleton.mpr ⟨a,congrArg Subtype.val eq⟩
  refine ⟨e,A,D,onto,nd,ker,output,strict,?_⟩
  by_cases large : ∃ i j,minor D i j≠0
  · exact Or.inr ⟨nonzeroLevels_finite M e A D ker output large,nonzeroCentre_dimension M e A D ker output large⟩
  push Not at large
  exact Or.inl (pureMixed_of_minors A D d.property strict large)

end DimensionGrowth.BaseLineSix
