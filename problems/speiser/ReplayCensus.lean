-- Replay census for labkit lean-batch (mkjob --root-module): every Speiser.* and SpeiserLean.* module, so the
-- per-module kernel replay covers the SpeiserLean files the v4.35.0 port edited (port_v435/), vendored ones included.
import Speiser.Assemble
import Speiser.Check
import Speiser.Converse
import Speiser.ConverseIff
import Speiser.Data
import Speiser.DataExt
import Speiser.Eta
import Speiser.Exprs
import Speiser.ExtExpr
import Speiser.Exterior
import Speiser.GBounds
import Speiser.Horizontal
import Speiser.Line
import Speiser.LowZeros
import Speiser.Main
import Speiser.PerZero
import Speiser.Sums
import SpeiserLean.GammaFactor
import SpeiserLean.Pair
import SpeiserLean.Speiser
import SpeiserLean.Vendor.ArdaDlvpTheta
import SpeiserLean.Vendor.PNTHadamardLogDerivative
import SpeiserLean.Xi
