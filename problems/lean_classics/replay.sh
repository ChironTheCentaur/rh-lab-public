#!/usr/bin/env bash
# Independent kernel replay with leanchecker (ships with the toolchain) of every LeanClassics module,
# plus a control: LeanClassics.KernelPlant holds an ill-typed theorem admitted with the kernel check
# off, and the replay MUST reject it. Covers the declarations of these modules; imported Mathlib and
# zeta23 declarations were kernel-checked when their .olean files were built.
set -u
cd "$(dirname "$0")"
lake build LeanClassics LeanClassics.KernelPlant >/dev/null 2>&1 || { echo "REPLAY FAIL: build failed"; exit 1; }
fail=0
for m in Hardy RiemannVonMangoldt Corollaries MertensCriterion PsiCriterion Gaps ZeroSums ZeroFree RealZeros DVP Lagarias XiMonotone ZeroSumConstant TrivialZeros ZeroExponent RiemannXi Lindelof Redheffer NormSqCriterion XiDerivZeros Hadamard HadamardProduct ZetaPartialFractions ZetaProduct VonKoch PiCriterion Omega ShortWindow MertensSecond MertensThird PNT Landau PrimeGaps MoebiusSum RHLindelof RHZetaBounds MertensRH RedhefferRH MoebiusSeries MoebiusLSeries Farey Nyman MoebiusDivN LiouvilleRH LiouvilleSeries Franel Riesz XiReal HardyLittlewood BaezDuarte WeakMertens LiouvilleLSeries LiouvilleDivN MertensConjecture ZetaContinuation LandauNonneg Polya VonKochSharp PiSharp Cramer VonMangoldtDivN MertensFirstRH MertensSecondRH MertensThirdRH SharpIff MertensFirstConstant PsiOne PsiOneIntegral PsiSign MertensSign PsiOmegaPM MertensOmegaPM LiouvilleOmega LiouvilleOmegaMinus OmegaOfZero Turan PsiSchmidt MertensSchmidt LiouvilleSchmidt WeakMertensSimple WeakLiouville ThetaSchmidt LiouvilleLandau PolyaSimple MoebiusBound TuranSimple RHLogBound RHLogDeriv RHLogUniform RHArgBound ZetaNearReal Convexity ConvexityLeft ZetaLowerBound ZetaLogDerivReal ZetaRealBounds ZetaInvBound ZetaMeanSquare ZetaInvMeanSquare ZetaFourthMoment ZetaLogDerivMeanSquare ZetaMeanValue DivisorProblem SquarefreeCount TotientSum SigmaSum RatioSums CoprimePairs OmegaSum TotientLogSum SigmaLogSum ChebyshevIdentity SquarefreeHarmonic TwoPowOmega GcdSum DivisorHarmonic SigmaTotientLSeries SquarefreeLSeries DivisorBound SigmaTotientBounds DivisorSqrt SigmaOmegaBounds TotientLower BigOmegaSum CoprimeCount OmegaVariance OmegaNormalOrder DivisorParity SigmaParity OddPerfect AbundancyUnbounded AbundancyMono DivisorSquareLSeries SquaredDivisorLSeries SigmaPowLSeries MoebiusPowLSeries GcdSumLSeries DivisorKLSeries DivisorCubeSum DivisorLogPower TotientSmall NTotientSum GcdShiftSum CoprimeResidueSum GcdMatrixDet GcdMatrixDetMoebius CentralBinomCongr CentralBinomCube HarmonicCongr CentralBinomTwo HarmonicSqCongr ChooseMulPrime CoprimeRootSum CoprimeRootSumMul CoprimeRootSumPrimePow CoprimeRootSumValues CoprimeRootSumDivisors UnitsProdPrimePow PowerSumModPrime PowSubOneQuotient ChoosePredPrime FactMulFactPrime HalfFactorialSq UnitsProdTwoPow LiCriterion EulerGammaBounds Robin Gronwall RobinCheck RobinFiniteA RobinFiniteB RobinFiniteC RobinFiniteD RobinFiniteE RobinFinite RobinSuperabundant; do
  if lake env leanchecker "LeanClassics.$m" >/dev/null 2>&1; then echo "ok    LeanClassics.$m"
  else echo "FAIL  LeanClassics.$m"; fail=1; fi
done
if lake env leanchecker LeanClassics.KernelPlant >/dev/null 2>&1; then
  echo "CONTROL FAIL: leanchecker accepted the planted ill-typed theorem"; fail=1
else echo "ok    control rejected (LeanClassics.KernelPlant)"; fi
[ $fail -eq 0 ] && echo "REPLAY PASS" || echo "REPLAY FAIL"
exit $fail
