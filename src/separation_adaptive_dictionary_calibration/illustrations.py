"""Draw the normalized stability curves and the four planar examples."""
from pathlib import Path
from itertools import permutations
import csv
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from . import plot_style as style

BLUE, ORANGE = style.COLORS[:2]

@plt.rc_context(style.STYLE)
def transition(output: Path):
    m = 3
    fig, axes = style.panels("Inverse stability", "Statistical resolution")
    fig.set_size_inches(6.4, 2.60)
    fig.subplots_adjust(left=.107, right=.968, bottom=.222, top=.844, wspace=.41)
    for i, a in enumerate(axes):
        k = 2 if i == 0 else 4
        x = np.logspace(-k, k, 161)
        # x = delta_b/Delta^m in (a) and N Delta^(2m) in (b).
        t = x if i == 0 else x**(-.5)
        y = np.minimum(t, t**(1/m))
        assert np.isclose(y[80],1.)
        a.set(xlim=(10.**(-k),10.**k), ylim=(.007,8.5))
        a.set_xticks([10.**p for p in range(-k,k+1,k//2)],
                     [rf'$10^{{{p}}}$' if p else '1' for p in range(-k,k+1,k//2)])
        a.set_yticks([.01,.1,1],['0.01','0.1','1'])
        a.axvline(1,color='#768892',lw=.9,ls=(0,(3,3)))
        for j,(sel,c) in enumerate([(t<=1,BLUE), (t>=1,ORANGE)]):
            a.plot(x[sel],y[sel],lw=2,color=c,linestyle='-' if j==0 else (0,(4,1.4)))
        a.plot([1],[1],'o',color=style.INK,ms=4.4,zorder=3)
    ax,bx=axes
    ax.set(xlabel=r'Feature error  $\delta_b/\Delta^m$',ylabel=r'Inverse bound  /  $\Delta$')
    bx.set(xlabel=r'Sample size  $N\Delta^{2m}$',ylabel=r'Rate  $r_N(\Delta)/\Delta$')
    for a,x,y,c,s in [(ax,.092,.65,BLUE,r'$1$'),(ax,10,.44,ORANGE,r'$1/m$'),
                      (bx,.011,.41,ORANGE,r'$-1/(2m)$'),(bx,125,.72,BLUE,r'$-1/2$')]:
        a.text(x,y,'Slope '+s,fontsize=9.4,color=c,ha='center',va='center',
               bbox=dict(facecolor='white',edgecolor='none',pad=.2))
    style.export(output, fig, 'transition')

def rows(results: Path, name):
    with (results / name).open() as fh:
        return list(csv.DictReader(fh))

@plt.rc_context(style.STYLE)
def geometry(results: Path, output: Path):
    m,s = 3,.4
    root = next(r for r in rows(results, 'roots.csv') if int(r['m'])==m)
    h,hp = (np.fromstring(root[k],sep=' ') for k in ('h','hp'))
    np.testing.assert_allclose([np.sum(h**k) for k in (1,2)],
                               [np.sum(hp**k) for k in (1,2)],atol=1e-13)
    z=np.arange(m)*np.pi/m
    pairs=[(z,z+np.array([s,0.,0.])),(.035*h,(.035+s)*h),
           (0*h,s*h),(s*h,s*hp)]
    info={r['path']:float(r['rho']) for r in rows(results, 'population.csv')
          if r['setting']=='baseline' and float(r['s'])==s and int(r['m'])==m}
    fig,axes=plt.subplots(2,4,figsize=(6.4,2.24))
    fig.subplots_adjust(left=.112,right=.997,bottom=.14,top=.824,wspace=.055,hspace=.14)
    for j,(name,key,(a,b)) in enumerate(zip(
            ('Separated','Near split','Exact split','Matched pair'),
            ('separated','near_split','exact_split','matched'),pairs)):
        rho=min(max(np.sqrt(2)*np.abs(np.sin(a-b[list(p)]))) for p in permutations(range(m)))
        np.testing.assert_allclose(rho,info[key],rtol=1e-12)
        # Rotate each pair rigidly to center the first dictionary at vertical.
        offset=np.pi/2 - np.mean(a)
        for i,(array,c) in enumerate([(a,BLUE),(b,ORANGE)]):
            ax=axes[i,j]
            ax.set(xlim=(-1.02,1.02),ylim=(-.06,1.15),aspect='equal')
            ax.axis('off')
            w=np.linspace(.37,np.pi-.37,201)
            ax.plot(np.cos(w),np.sin(w),lw=.8,color='#C8D2D8')
            if i==1:
                for angle in np.unique(a)+offset:
                    ax.plot([0,np.cos(angle)],[0,np.sin(angle)],lw=1.,ls=(0,(2,1.4)),color='#8195A3')
            narrow=(j==1 and i==0)
            for angle in np.unique(array)+offset:
                u,v=np.cos(angle),np.sin(angle)
                ax.plot([0,u],[0,v],lw=.7 if narrow else 1.45,color=c,solid_capstyle='round')
                ax.plot(u,v,marker='o' if i==0 else 's',ms=1.28 if narrow else 4.1,
                        color=c,mew=0)
            ax.plot(0,0,'o',ms=2.2,color=style.INK)
            if i==0 and j==2: ax.text(.13,.94,r'$\times 3$',fontsize=10,color=c)
            if i==0: ax.set_title(name,fontsize=10,weight='semibold',pad=4.5)
            if j==0:
                ax.text(-.045,.55,('First','Second')[i],transform=ax.transAxes,
                        fontsize=9.5,ha='right',va='center',color=c,weight='semibold')
            if i==1:
                ax.text(.5,-.13,rf'$\rho_X={rho:.3f}$',transform=ax.transAxes,
                        ha='center',va='top',fontsize=10.5)
    style.export(output, fig, 'geometry')

def draw(results: Path, output: Path):
    transition(output)
    geometry(results, output)
