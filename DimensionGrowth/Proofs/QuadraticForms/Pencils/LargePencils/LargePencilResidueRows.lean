/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRowTheorem
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularCentre
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSingleTransform
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularDeterminantOpen
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularResidueFrame
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilScaledModel

/-! The count for large regular binary pencils, in the original residue coordinates with an arbitrary vertex.
The same determinant open serves the single and both nonopposite endpoints. -/
public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.RegularPencil
open SixRegular (determinantOpen_originalAt splitModelAt)
open Pencil.ZeroCentre (regularMember)

/-- The two endpoint estimates and the single transform use one determinant open
in the original residue coordinates. The opposite row is on the full space,
as required by the separate endpoint-deletion estimate. -/
@[expose] def residueEstimates {k : Type} [Field k] [Fintype k] {n : ℕ}
    (F : Poly k n) (m : ℕ) (C : ℝ) (d b : ℕ) : Prop :=
  ∃ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)),admissibleOpen H O (n+(2+m+1)) ∧
    let S := {x : Vec k n | geomGrid O x}
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
      fitsFifth (fun z ↦ if front z∈vertex F then 0 else
        scalarPiece ψ F S (fun _ _ a b ↦ a*b*(a+b)≠0) (front z) (back z)) C d ∧
      fitsFifth (fun z ↦ if front z∈vertex F then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a b ↦ b≠0 ∧ a= -b) (front z) (back z)) 2 b ∧
      ∀ l, let T := singleFT ψ (centered F S) l
        (¬(∀ v∈vertex F,dot l v=0) → T=0) ∧
          ‖T‖≤residueSize k^(((n-(m+2):ℕ):ℝ)+((m:ℝ)/2+2))

/-- The vertex-free nonopposite row table at one tangent width. -/
@[expose] def effectiveNonoppositeRows (m : ℕ) : Prop :=
    ∃ (C : ℝ) (d p₀ : ℕ), 0≤C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (P : Pencil k m) (F : Poly k (m+2)) (ψ : AddChar k ℂ), ψ≠1 → geoForm 3 F → P.regular →
      (∀ t : Vec (Alg k) 2, t≠0 → 3≤(t 0 • P.M₀.map (algebraMap k (Alg k))+
        t 1 • P.M₁.map (algebraMap k (Alg k))).rank) →
      (∀ x,eval x F=quad (P.matrix (back x)) (front x)+dot (fun i ↦ eval (back x) (P.b i)) (front x)+eval (back x) P.C) →
      let S := {x : Vec k (m+2) | regularMember P (back x)}
      fitsFifth (fun z ↦ if front z=0 then 0 else
        scalarPiece ψ F S (fun _ _ a b ↦ a*b*(a+b)≠0) (front z) (back z)) C d

/-- Both scalar tables and the single transform live on the original n coordinates.
The exceptional displacements in the two tables are precisely the vertex shifts. -/
theorem originalRows_of_nonopposite (m n : ℕ) (wide : 7≤m) (localRows : effectiveNonoppositeRows m) :
    ∃ (C : ℝ) (d b p₀ : ℕ), 0≤C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k n),geoForm 3 F → pencilCase F m Pencil.regular →
      residueEstimates F m C d b := by
  obtain ⟨C,d,p,nn,first⟩ := localRows
  obtain ⟨b,last⟩ := oppositeCubic_fitsFifth quadraticAndScalarSums_proved (m+2) (by omega)
  obtain ⟨d',lift₁⟩ := fitsFifth_scalarPiece_surjectivePullback (m+2) n d
  obtain ⟨b',lift₂⟩ := fitsFifth_scalarPiece_surjectivePullback (m+2) n b
  refine ⟨C,d',b',max m p,nn,?_⟩
  intro k _ _ large F geo branch
  have ch : m<ringChar k := (le_max_left ..).trans_lt large
  have size : 3≤Fintype.card k := (show 3≤ringChar k by omega).trans (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have nz (i : ℕ) (pos : 0 < i) (bound : i≤3) : (i:k)≠0 := fun eq ↦
    (show i<ringChar k by omega).not_ge (Nat.le_of_dvd pos ((ringChar.spec k i).mp eq))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  have eff := branch.choose_spec.1
  obtain ⟨P,actual,reg,_,ranks⟩ := residueModel (by omega : 5≤m) ch geo branch
  obtain ⟨G,L,J,split,poly,g,full,form⟩ := splitModelAt m size geo eff P actual
  have onto : Function.Surjective L := fun y ↦ ⟨J y,split y⟩
  let N := ((LinearMap.snd k (Vec k m) (Vec k 2)).comp (splitEndpointCoordinates k m 2).toLinearMap).comp L
  have surN : Function.Surjective N := Prod.snd_surjective.comp ((splitEndpointCoordinates k m 2).surjective.comp onto)
  obtain ⟨⟨H,adm⟩,grid⟩ := determinantOpen_originalAt (by omega : 0<m) N surN P reg
  refine ⟨H,_,adm,?_⟩
  intro S ψ nt
  let A := {x : Vec k (m+2) | regularMember P (back (m:=m) x)}
  have masks : S=L ⁻¹' A := Set.ext grid
  have vtx := surjectiveQuotient_vertex_of_effective L onto G poly eff
  have model (x : Vec k (m+2)) := form (front (n:=2) x) (back (m:=m) x)
  have pack (x : Vec k (m+2)) : Fin.append (front (n:=2) x) (back (m:=m) x)=x := Fin.append_castAdd_natAdd
  simp only [pack] at model
  let E := ({0} : Set (Vec k (m+2)))
  let nonopp := fun (_ _ : Vec k (m+2)) (a b : k) ↦ a*b*(a+b)≠0
  let opp := fun (_ _ : Vec k (m+2)) (a b : k) ↦ b≠0 ∧ a= -b
  have orig := first k ((le_max_right ..).trans_lt large) P G ψ nt g reg ranks model
  have all := lift₁ k L onto ψ nt G A E nonopp C nn (by simpa only [E,Set.mem_singleton_iff] using orig)
  have rank := Pencil.regularOppositeRankStrata (by omega : 5≤m) (by omega) P g.1 reg ranks model
  let V := (⊥ : Submodule (Alg k) (Vec (Alg k) (m+2)))
  have away (x : Vec k (m+2)) : geomGrid (V:Set _) x ↔ x=0 := by
    change extendVec (algebraMap k (Alg k)) x=0 ↔ x=0
    simp [extendVec,_root_.funext_iff]
  have oppRows := last k G ψ V g.1 full nt (by omega) (fun j ↦ by simpa [V] using rank j)
  have lifted := lift₂ k L onto ψ nt G Set.univ E opp 2 (by norm_num)
    (by simpa only [E,Set.mem_singleton_iff,away] using oppRows)
  refine ⟨?_,?_,?_⟩
  · rw [vtx]
    simpa only [masks,E,Set.mem_singleton_iff,SetLike.mem_coe,LinearMap.mem_ker,nonopp,poly] using all
  · rw [vtx]
    simpa only [E,Set.mem_singleton_iff,SetLike.mem_coe,LinearMap.mem_ker,Set.preimage_univ,opp,poly] using lifted
  · intro l
    rw [masks,vtx,poly]
    exact SixRegular.singleTransform_pullbackAt P G form L J split ψ nt (by omega) l

theorem originalRows (poles : Claim.pencilRows) (m n : ℕ) (wide : 9≤m) :
    ∃ (C : ℝ) (d b p₀ : ℕ), 0≤C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k n),geoForm 3 F → pencilCase F m Pencil.regular →
      residueEstimates F m C d b :=
  originalRows_of_nonopposite m n (by omega) (Pencil.nonoppositeRows_of_nine poles m wide)

/-- A bounded-norm element for the original integral equation works simultaneously
for every good residue map, every nontrivial additive character and both endpoints. -/
theorem goodReductionRows (poles : Claim.pencilRows) (K : Type) [Field K] [NumberField K]
    (m n : ℕ) (wide : 9≤m) :
    ∃ (C : ℝ) (d b p₀ D : ℕ), 0≤C ∧
      ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → (∀ a, integralWidth (F.coeff a : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → pencilCase f m Pencil.regular →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm : ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] [Fintype k] (ρ : 𝓞 K →+* k), ρ z≠0 → p₀<ringChar k →
          let G := map ρ F
          geoForm 3 G ∧ pencilCase G m Pencil.regular ∧ residueEstimates G m C d b := by
  obtain ⟨C,d,b,p₀,nn,rows⟩ := originalRows poles m n wide
  obtain ⟨D,cert⟩ := pencilCase_certificate m n K
  refine ⟨C,d,b,p₀,D,nn,?_⟩
  intro F T two width f geo branch
  obtain ⟨z,nz,norm,keep⟩ := cert F T two
    (IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1) width geo branch
  refine ⟨z,nz,norm,?_⟩
  intro k _ _ ρ good char G
  obtain ⟨integral,pencil⟩ := keep k ρ good
  exact ⟨integral,pencil,rows k char G integral pencil⟩

end DimensionGrowth.RegularPencil
